'use strict';

const path = require('path');
const http = require('http');
const crypto = require('crypto');
const express = require('express');
const { Server } = require('socket.io');

const PORT = process.env.PORT || 3000;

/* ------------------------------------------------------------------ */
/* IMPOSTAZIONI: qui puoi cambiare i tempi e le regole senza toccare   */
/* il resto del codice. I tempi sono in secondi.                       */
/* ------------------------------------------------------------------ */
const SECONDI = {
  notte: 40,
  dibattito: 120,
  votazione: 40,
  ballottaggio: 20
};
const MIN_GIOCATORI = 5;
const MAX_GIOCATORI = 20;
// Tempo concesso per rientrare dopo una disconnessione (ricarica della
// pagina, telefono bloccato, rete che cade) prima di essere eliminati.
const SECONDI_PER_RIENTRARE = 30;
// false: la Puttana non muore mai per l'attacco diretto dei Lupi.
// true:  muore se in quella notte non ha scelto nessuno (era a casa).
const PUTTANA_VULNERABILE_SE_RESTA_A_CASA = false;

function numeroLupi(n) {
  return Math.max(1, Math.floor(n * 0.4));
}

/* ------------------------------------------------------------------ */
/* Server web                                                          */
/* ------------------------------------------------------------------ */
const app = express();
app.disable('x-powered-by');
app.use(express.static(path.join(__dirname, 'public')));

const server = http.createServer(app);
const io = new Server(server, { maxHttpBufferSize: 10000 });

/** codice stanza -> stanza */
const stanze = new Map();

const FASI_GIORNO = ['dibattito', 'votazione', 'ballottaggio'];
const inPartita = (s) => s.fase === 'notte' || FASI_GIORNO.includes(s.fase);

/* ------------------------------------------------------------------ */
/* Utilità                                                             */
/* ------------------------------------------------------------------ */
const aCaso = (lista) => lista[crypto.randomInt(lista.length)];

function mescola(lista) {
  const a = lista.slice();
  for (let i = a.length - 1; i > 0; i--) {
    const j = crypto.randomInt(i + 1);
    [a[i], a[j]] = [a[j], a[i]];
  }
  return a;
}

function nuovoCodice() {
  const lettere = 'ABCDEFGHIJKLMNOPQRSTUVWXYZ';
  let codice;
  do {
    codice = '';
    for (let i = 0; i < 4; i++) codice += lettere[crypto.randomInt(lettere.length)];
  } while (stanze.has(codice));
  return codice;
}

function pulisci(testo, max) {
  if (typeof testo !== 'string') return '';
  const pulito = testo.replace(/[\u0000-\u001f\u007f\u200b-\u200f\u202a-\u202e\u2066-\u2069]/g, ' ')
    .replace(/\s+/g, ' ').trim();
  return Array.from(pulito).slice(0, max).join('').trim();
}

function elenco(nomi) {
  if (nomi.length < 2) return nomi.join('');
  return nomi.slice(0, -1).join(', ') + ' e ' + nomi[nomi.length - 1];
}

const tutti = (s) => Array.from(s.giocatori.values());
const vivi = (s) => tutti(s).filter((g) => g.vivo);
const lupiVivi = (s) => vivi(s).filter((g) => g.ruolo === 'lupo');
const vivoConRuolo = (s, ruolo) => vivi(s).find((g) => g.ruolo === ruolo);

/** Vede tutto chi è stato eliminato, e chiunque a partita finita. */
const vedeTutto = (s, g) => s.fase === 'fine' || (inPartita(s) && !g.vivo);

/* ------------------------------------------------------------------ */
/* Messaggi (chat e registro degli eventi)                             */
/* ------------------------------------------------------------------ */
// canale: 'villaggio' (tutti) | 'branco' (Lupi e spettatori)
//         'spettatori' (solo spettatori) | 'privato' (solo g.id === per)
function puoLeggere(s, g, m) {
  if (m.canale === 'villaggio') return true;
  if (m.canale === 'privato') return m.per === g.id;
  if (vedeTutto(s, g)) return true;
  return m.canale === 'branco' && g.ruolo === 'lupo';
}

function scrivi(s, canale, tipo, testo, altro) {
  const m = Object.assign({ id: ++s.contatore, canale, tipo, testo, giorno: s.giorno }, altro);
  s.messaggi.push(m);
  if (s.messaggi.length > 600) s.messaggi.shift();
  for (const g of s.giocatori.values()) {
    if (g.socketId && puoLeggere(s, g, m)) io.to(g.socketId).emit('messaggio', m);
  }
}

const evento = (s, tipo, testo) => scrivi(s, 'villaggio', tipo, testo);

function inviaStorico(s, g) {
  if (g.socketId) io.to(g.socketId).emit('storico', s.messaggi.filter((m) => puoLeggere(s, g, m)));
}

/* ------------------------------------------------------------------ */
/* Stato personalizzato: ogni giocatore riceve solo ciò che può sapere */
/* ------------------------------------------------------------------ */
function bersagli(s, g) {
  if (!g.vivo) return [];
  const altri = vivi(s).filter((x) => x.id !== g.id);
  if (s.fase === 'notte') {
    if (g.ruolo === 'lupo') return altri.filter((x) => x.ruolo !== 'lupo').map((x) => x.id);
    if (g.ruolo === 'guardia') return (g.autoprotezioneUsata ? altri : vivi(s)).map((x) => x.id);
    if (g.ruolo === 'veggente' || g.ruolo === 'puttana') return altri.map((x) => x.id);
    return [];
  }
  if (s.fase === 'votazione') return altri.map((x) => x.id);
  if (s.fase === 'ballottaggio') return altri.filter((x) => s.candidati.includes(x.id)).map((x) => x.id);
  return [];
}

function sceltaDi(s, g) {
  if (s.fase === 'notte') {
    if (g.ruolo === 'lupo') return s.notte.lupi[g.id] || null;
    return s.notte[g.ruolo] || null;
  }
  if (s.fase === 'votazione' || s.fase === 'ballottaggio') return s.voti[g.id] || null;
  return null;
}

function statoPer(s, g) {
  const onnisciente = vedeTutto(s, g);
  const lupo = g.ruolo === 'lupo';
  const votando = s.fase === 'votazione' || s.fase === 'ballottaggio';
  const stato = {
    codice: s.codice,
    fase: s.fase,
    giorno: s.giorno,
    turno: s.turno,
    restante: s.scadenza ? Math.max(0, s.scadenza - Date.now()) : null,
    durata: s.durata,
    hostId: s.hostId,
    minimo: MIN_GIOCATORI,
    annuncio: s.annuncio,
    vincitore: s.vincitore,
    candidati: s.fase === 'ballottaggio' ? s.candidati : null,
    salto: s.fase === 'dibattito'
      ? { premuti: s.salti.size, servono: Math.floor(vivi(s).length / 2) + 1, io: s.salti.has(g.id) }
      : null,
    io: {
      id: g.id,
      nome: g.nome,
      ruolo: g.ruolo,
      vivo: g.vivo,
      spettatore: inPartita(s) && !g.vivo,
      autoprotezioneUsata: g.autoprotezioneUsata,
      scelta: sceltaDi(s, g),
      bersagli: bersagli(s, g),
      visioni: g.visioni
    },
    giocatori: tutti(s).map((x) => {
      const dati = { id: x.id, nome: x.nome, vivo: x.vivo, connesso: !!x.socketId };
      if (x.ruolo && (onnisciente || x.id === g.id || (lupo && x.ruolo === 'lupo'))) dati.ruolo = x.ruolo;
      if (votando) dati.haVotato = !!s.voti[x.id];
      return dati;
    })
  };
  if (s.fase === 'notte' && (onnisciente || lupo)) stato.votiLupi = s.notte.lupi;
  return stato;
}

function aggiorna(s) {
  for (const g of s.giocatori.values()) {
    if (g.socketId) io.to(g.socketId).emit('stato', statoPer(s, g));
  }
}

/* ------------------------------------------------------------------ */
/* Fasi di gioco                                                       */
/* ------------------------------------------------------------------ */
function entraInFase(s, fase, secondi, allaScadenza) {
  clearTimeout(s.timer);
  s.timer = null;
  s.fase = fase;
  s.turno++;
  s.durata = secondi ? secondi * 1000 : null;
  s.scadenza = secondi ? Date.now() + s.durata : null;
  if (secondi) {
    s.timer = setTimeout(() => {
      try { allaScadenza(s); } catch (e) { console.error('Errore di fase:', e); }
    }, s.durata);
  }
}

function iniziaPartita(s) {
  // Chi è disconnesso al momento del via resta fuori dalla partita.
  for (const g of tutti(s)) if (!g.socketId) rimuovi(s, g);

  const giocatori = mescola(tutti(s));
  const n = giocatori.length;
  const ruoli = Array(numeroLupi(n)).fill('lupo').concat(['guardia', 'veggente', 'puttana']);
  while (ruoli.length < n) ruoli.push('villico');
  const mischiati = mescola(ruoli);

  giocatori.forEach((g, i) => {
    g.ruolo = mischiati[i];
    g.vivo = true;
    g.autoprotezioneUsata = false;
    g.visioni = {};
  });

  s.messaggi = [];
  s.giorno = 0;
  s.vincitore = null;
  s.annuncio = null;
  iniziaNotte(s);

  for (const g of giocatori) {
    inviaStorico(s, g);
    const compagni = g.ruolo === 'lupo'
      ? giocatori.filter((x) => x.ruolo === 'lupo' && x.id !== g.id).map((x) => x.nome)
      : [];
    if (g.socketId) io.to(g.socketId).emit('ruolo', { ruolo: g.ruolo, compagni });
  }
}

function iniziaNotte(s) {
  s.giorno++;
  s.notte = { lupi: {}, guardia: null, veggente: null, puttana: null };
  s.voti = {};
  s.candidati = [];
  s.salti.clear();
  entraInFase(s, 'notte', SECONDI.notte, risolviNotte);
  evento(s, 'notte', `Notte ${s.giorno}. Tutti dormono, tranne i Lupi.`);
  aggiorna(s);
}

function notteCompleta(s) {
  if (!lupiVivi(s).every((l) => s.notte.lupi[l.id])) return false;
  return ['guardia', 'veggente', 'puttana'].every((r) => !vivoConRuolo(s, r) || s.notte[r]);
}

/** Restituisce gli id più votati. `ammessi` limita il conteggio. */
function piuVotati(voti, ammessi) {
  const conto = new Map(ammessi.map((id) => [id, 0]));
  for (const id of Object.values(voti)) if (conto.has(id)) conto.set(id, conto.get(id) + 1);
  const max = Math.max(...conto.values());
  return { max, primi: ammessi.filter((id) => conto.get(id) === max) };
}

function risolviNotte(s) {
  const morti = new Set();
  const puttana = vivoConRuolo(s, 'puttana');
  const guardia = vivoConRuolo(s, 'guardia');
  const protetto = guardia ? s.notte.guardia : null;
  const ospite = puttana ? s.notte.puttana : null;

  // a) La Puttana che passa la notte da un Lupo muore.
  const giocatoreOspite = ospite && s.giocatori.get(ospite);
  if (giocatoreOspite && giocatoreOspite.vivo && giocatoreOspite.ruolo === 'lupo') morti.add(puttana.id);

  // b) La vittima dei Lupi (a parità di voti decide il caso).
  let vittima = null;
  const votiLupi = {};
  for (const l of lupiVivi(s)) if (s.notte.lupi[l.id]) votiLupi[l.id] = s.notte.lupi[l.id];
  if (Object.keys(votiLupi).length) {
    const { primi } = piuVotati(votiLupi, vivi(s).map((g) => g.id));
    vittima = s.giocatori.get(aCaso(primi));
  }
  if (vittima) {
    const salvaPuttana = vittima.ruolo === 'puttana' && (ospite || !PUTTANA_VULNERABILE_SE_RESTA_A_CASA);
    if (salvaPuttana) {
      scrivi(s, 'spettatori', 'evento', `I Lupi cercavano ${vittima.nome}, ma la Puttana non muore nell'attacco.`);
    } else if (vittima.id === protetto) {
      scrivi(s, 'spettatori', 'evento', `La Guardia ha salvato ${vittima.nome} dai Lupi.`);
    } else {
      morti.add(vittima.id);
      if (puttana && ospite === vittima.id) morti.add(puttana.id);
    }
  }

  const nomi = [];
  for (const id of morti) {
    const g = s.giocatori.get(id);
    nomi.push(g.nome);
    g.vivo = false;
  }
  const testo = nomi.length === 0 ? 'Nessuno è morto questa notte.'
    : nomi.length === 1 ? `Questa notte è stato sbranato un abitante: ${nomi[0]}.`
      : `Questa notte sono stati sbranati ${elenco(nomi)}.`;
  s.annuncio = testo;
  evento(s, nomi.length ? 'morte' : 'alba', testo);
  if (controllaVittoria(s)) return;

  for (const id of morti) inviaStorico(s, s.giocatori.get(id));
  s.salti.clear();
  entraInFase(s, 'dibattito', SECONDI.dibattito, iniziaVotazione);
  evento(s, 'giorno', `Giorno ${s.giorno}. Discutete: chi è il Lupo?`);
  aggiorna(s);
}

function saltoRaggiunto(s) {
  return s.salti.size > vivi(s).length / 2;
}

function iniziaVotazione(s) {
  s.voti = {};
  entraInFase(s, 'votazione', SECONDI.votazione, chiudiVotazione);
  evento(s, 'voto', 'Si vota: chi va al rogo?');
  aggiorna(s);
}

function votoCompleto(s) {
  return vivi(s).every((g) => s.voti[g.id]);
}

function riepilogoVoti(s) {
  const righe = Object.entries(s.voti).map(([da, a]) =>
    `${s.giocatori.get(da).nome} ha votato ${s.giocatori.get(a).nome}`);
  evento(s, 'evento', righe.length ? righe.join('; ') + '.' : 'Nessuno ha votato.');
}

function chiudiVotazione(s) {
  riepilogoVoti(s);
  const { max, primi } = piuVotati(s.voti, vivi(s).map((g) => g.id));
  if (primi.length === 1) return rogo(s, primi[0]);
  s.candidati = primi;
  s.voti = {};
  const nomi = elenco(primi.map((id) => s.giocatori.get(id).nome));
  entraInFase(s, 'ballottaggio', SECONDI.ballottaggio, chiudiBallottaggio);
  evento(s, 'voto', max === 0
    ? 'Nessun voto: ballottaggio tra tutti i vivi.'
    : `Parità! Ballottaggio tra ${nomi}.`);
  aggiorna(s);
}

function chiudiBallottaggio(s) {
  riepilogoVoti(s);
  const { primi } = piuVotati(s.voti, s.candidati);
  if (primi.length === 1) return rogo(s, primi[0]);
  const perdente = aCaso(primi);
  const nomi = primi.map((id) => s.giocatori.get(id).nome);
  const nomePerdente = s.giocatori.get(perdente).nome;
  evento(s, 'moneta', `🪙 Ancora parità tra ${elenco(nomi)}. Lancio della moneta: perde ${nomePerdente}.`);
  for (const g of tutti(s)) {
    if (g.socketId) io.to(g.socketId).emit('moneta', { nomi, perdente: nomePerdente });
  }
  rogo(s, perdente);
}

function rogo(s, id) {
  const g = s.giocatori.get(id);
  g.vivo = false;
  s.annuncio = `Al rogo: ${g.nome}.`;
  evento(s, 'morte', `🔥 Il villaggio ha mandato al rogo ${g.nome}.`);
  if (controllaVittoria(s)) return;
  inviaStorico(s, g);
  iniziaNotte(s);
}

function controllaVittoria(s) {
  const lupi = lupiVivi(s).length;
  const altri = vivi(s).length - lupi;
  if (lupi > 0 && altri > 0) return false;
  s.vincitore = lupi === 0 ? 'villici' : 'lupi';
  entraInFase(s, 'fine', 0);
  evento(s, 'fine', s.vincitore === 'villici'
    ? 'Tutti i Lupi sono stati eliminati: vincono i Villici!'
    : 'Sono rimasti solo i Lupi: vincono i Lupi!');
  for (const g of s.giocatori.values()) inviaStorico(s, g);
  aggiorna(s);
  return true;
}

function tornaInLobby(s) {
  for (const g of tutti(s)) {
    if (!g.socketId) { rimuovi(s, g); continue; }
    g.ruolo = null;
    g.vivo = true;
    g.visioni = {};
    g.autoprotezioneUsata = false;
  }
  s.messaggi = [];
  s.vincitore = null;
  s.annuncio = null;
  s.giorno = 0;
  entraInFase(s, 'lobby', 0);
  for (const g of s.giocatori.values()) inviaStorico(s, g);
  aggiorna(s);
}

/* ------------------------------------------------------------------ */
/* Ingressi, uscite e disconnessioni                                   */
/* ------------------------------------------------------------------ */
function creaGiocatore(nome, socket) {
  return {
    id: crypto.randomBytes(6).toString('hex'),
    chiave: crypto.randomBytes(18).toString('hex'), // segreta, serve per rientrare
    nome,
    socketId: socket.id,
    timerRientro: null,
    eraHost: false,
    ruolo: null,
    vivo: true,
    autoprotezioneUsata: false,
    visioni: {},
    ultimoMessaggio: 0
  };
}

function rimuovi(s, g) {
  clearTimeout(g.timerRientro);
  s.giocatori.delete(g.id);
}

function passaHost(s) {
  const attuale = s.giocatori.get(s.hostId);
  if (attuale && attuale.socketId) return;
  const nuovo = tutti(s).find((g) => g.socketId);
  if (!nuovo) return;
  if (attuale) attuale.eraHost = true;
  s.hostId = nuovo.id;
  evento(s, 'evento', `${nuovo.nome} è ora l'host della stanza.`);
}

/** Elimina la stanza se non c'è più nessuno e nessuno può rientrare. */
function chiudiSeVuota(s) {
  if (tutti(s).some((g) => g.socketId || g.timerRientro)) return false;
  clearTimeout(s.timer);
  stanze.delete(s.codice);
  return true;
}

/** Un giocatore vivo abbandona la partita: eliminato. */
function eliminaPerAbbandono(s, g) {
  g.vivo = false;
  evento(s, 'morte', `${g.nome} ha lasciato il villaggio ed è fuori dalla partita.`);

  // I voti di chi è uscito, o contro di lui, non valgono più.
  s.salti.delete(g.id);
  for (const voti of [s.voti, s.notte.lupi]) {
    delete voti[g.id];
    for (const k of Object.keys(voti)) if (voti[k] === g.id) delete voti[k];
  }
  if (controllaVittoria(s)) return;

  if (s.fase === 'ballottaggio' && s.candidati.includes(g.id)) {
    s.candidati = s.candidati.filter((id) => id !== g.id);
    if (s.candidati.length < 2) {
      s.annuncio = `${g.nome} ha lasciato il villaggio: ballottaggio annullato, nessun rogo.`;
      evento(s, 'evento', 'Ballottaggio annullato: nessun rogo oggi.');
      iniziaNotte(s);
      return;
    }
  }
  if (!avanzaSePronta(s)) aggiorna(s);
}

/** Chiude la fase in anticipo se tutti hanno già agito. */
function avanzaSePronta(s) {
  if (s.fase === 'notte' && notteCompleta(s)) risolviNotte(s);
  else if (s.fase === 'dibattito' && saltoRaggiunto(s)) iniziaVotazione(s);
  else if (s.fase === 'votazione' && votoCompleto(s)) chiudiVotazione(s);
  else if (s.fase === 'ballottaggio' && votoCompleto(s)) chiudiBallottaggio(s);
  else return false;
  return true;
}

function nonPiuConnesso(s, g) {
  g.timerRientro = null;
  if (s.fase === 'lobby') {
    rimuovi(s, g);
    if (chiudiSeVuota(s)) return;
    passaHost(s);
    aggiorna(s);
    return;
  }
  if (chiudiSeVuota(s)) return;
  if (inPartita(s) && g.vivo) eliminaPerAbbandono(s, g);
}

function disconnesso(s, g) {
  g.socketId = null;
  clearTimeout(g.timerRientro);
  g.timerRientro = setTimeout(() => {
    try { nonPiuConnesso(s, g); } catch (e) { console.error('Errore di uscita:', e); }
  }, SECONDI_PER_RIENTRARE * 1000);
  passaHost(s);
  aggiorna(s);
}

function esce(s, g) {
  g.socketId = null;
  clearTimeout(g.timerRientro);
  g.chiave = null; // chi esce volontariamente non può rientrare
  nonPiuConnesso(s, g);
  if (stanze.has(s.codice)) {
    passaHost(s);
    aggiorna(s);
  }
}

/* ------------------------------------------------------------------ */
/* Eventi dei client                                                   */
/* ------------------------------------------------------------------ */
io.on('connection', (socket) => {
  let stanza = null;
  let io_ = null; // il giocatore collegato a questo socket

  /** Registra un evento protetto: un dato malformato non ferma il server. */
  const su = (nome, gestore) => {
    socket.on(nome, (dati, risposta) => {
      if (typeof dati === 'function') { risposta = dati; dati = {}; }
      const rispondi = typeof risposta === 'function' ? risposta : () => {};
      try {
        gestore(dati && typeof dati === 'object' ? dati : {}, rispondi);
      } catch (e) {
        console.error(`Errore nell'evento "${nome}":`, e);
        rispondi({ errore: 'Qualcosa non ha funzionato. Riprova.' });
      }
    });
  };

  const entra = (s, g, rispondi) => {
    stanza = s;
    io_ = g;
    rispondi({ ok: true, codice: s.codice, chiave: g.chiave });
    inviaStorico(s, g);
    aggiorna(s);
  };

  su('crea', (dati, rispondi) => {
    if (stanza) return rispondi({ errore: 'Sei già in una stanza.' });
    const nome = pulisci(dati.nome, 16);
    if (!nome) return rispondi({ errore: 'Scrivi un nickname per giocare.' });
    const g = creaGiocatore(nome, socket);
    const s = {
      codice: nuovoCodice(),
      hostId: g.id,
      giocatori: new Map([[g.id, g]]),
      fase: 'lobby',
      turno: 0,
      giorno: 0,
      timer: null,
      scadenza: null,
      durata: null,
      notte: { lupi: {}, guardia: null, veggente: null, puttana: null },
      voti: {},
      candidati: [],
      salti: new Set(),
      annuncio: null,
      vincitore: null,
      messaggi: [],
      contatore: 0
    };
    stanze.set(s.codice, s);
    entra(s, g, rispondi);
  });

  su('entra', (dati, rispondi) => {
    if (stanza) return rispondi({ errore: 'Sei già in una stanza.' });
    const nome = pulisci(dati.nome, 16);
    if (!nome) return rispondi({ errore: 'Scrivi un nickname per giocare.' });
    const codice = pulisci(dati.codice, 4).toUpperCase();
    if (codice.length < 4) return rispondi({ errore: 'Il codice stanza ha 4 lettere.' });
    const s = stanze.get(codice);
    if (!s) return rispondi({ errore: `La stanza ${codice} non esiste. Controlla il codice.` });
    if (s.fase !== 'lobby') return rispondi({ errore: 'Partita già in corso. Entra quando tornano in lobby.' });
    if (s.giocatori.size >= MAX_GIOCATORI) return rispondi({ errore: `La stanza è piena (massimo ${MAX_GIOCATORI}).` });
    if (tutti(s).some((x) => x.nome.toLowerCase() === nome.toLowerCase())) {
      return rispondi({ errore: 'Nickname già usato in questa stanza. Scegline un altro.' });
    }
    const g = creaGiocatore(nome, socket);
    s.giocatori.set(g.id, g);
    passaHost(s);
    entra(s, g, rispondi);
  });

  su('rientra', (dati, rispondi) => {
    if (stanza) return rispondi({ errore: 'Sei già in una stanza.' });
    const s = stanze.get(String(dati.codice || ''));
    const g = s && typeof dati.chiave === 'string' && tutti(s).find((x) => x.chiave && x.chiave === dati.chiave);
    if (!g) return rispondi({ errore: 'La stanza non esiste più.' });
    if (g.socketId && g.socketId !== socket.id) io.to(g.socketId).emit('sostituito');
    clearTimeout(g.timerRientro);
    g.timerRientro = null;
    g.socketId = socket.id;
    if (g.eraHost) { g.eraHost = false; s.hostId = g.id; }
    passaHost(s);
    entra(s, g, rispondi);
  });

  /** Vero solo se questo socket è ancora quello attivo del giocatore. */
  const attivo = () => stanza && io_ && io_.socketId === socket.id;

  su('esci', (dati, rispondi) => {
    if (attivo()) esce(stanza, io_);
    stanza = null;
    io_ = null;
    rispondi({ ok: true });
  });

  su('inizia', (dati, rispondi) => {
    if (!attivo() || stanza.fase !== 'lobby') return;
    if (stanza.hostId !== io_.id) return rispondi({ errore: "Solo l'host può iniziare la partita." });
    if (tutti(stanza).filter((g) => g.socketId).length < MIN_GIOCATORI) {
      return rispondi({ errore: `Servono almeno ${MIN_GIOCATORI} giocatori connessi.` });
    }
    iniziaPartita(stanza);
    rispondi({ ok: true });
  });

  su('lobby', () => {
    if (attivo() && stanza.fase === 'fine' && stanza.hostId === io_.id) tornaInLobby(stanza);
  });

  su('salta', () => {
    if (!attivo() || stanza.fase !== 'dibattito' || !io_.vivo) return;
    stanza.salti.add(io_.id);
    if (!avanzaSePronta(stanza)) aggiorna(stanza);
  });

  su('scegli', (dati, rispondi) => {
    if (!attivo() || dati.turno !== stanza.turno) return rispondi({ errore: 'La fase è già finita.' });
    const s = stanza;
    const g = io_;
    if (!bersagli(s, g).includes(dati.id)) return rispondi({ errore: 'Non puoi scegliere questo giocatore.' });
    const b = s.giocatori.get(dati.id);

    if (s.fase === 'notte') {
      if (g.ruolo === 'lupo') {
        // I Lupi possono cambiare idea finché la notte non finisce.
        if (s.notte.lupi[g.id] === b.id) return rispondi({ ok: true });
        s.notte.lupi[g.id] = b.id;
        scrivi(s, 'branco', 'evento', `${g.nome} vuole sbranare ${b.nome}.`);
      } else {
        if (s.notte[g.ruolo]) return rispondi({ errore: 'Hai già scelto per questa notte.' });
        s.notte[g.ruolo] = b.id;
        if (g.ruolo === 'guardia') {
          if (b.id === g.id) g.autoprotezioneUsata = true;
          scrivi(s, 'spettatori', 'evento', `La Guardia ${g.nome} protegge ${b.id === g.id ? 'se stessa' : b.nome}.`);
        } else if (g.ruolo === 'puttana') {
          scrivi(s, 'spettatori', 'evento', `La Puttana ${g.nome} passa la notte da ${b.nome}.`);
        } else {
          const lupo = b.ruolo === 'lupo';
          const esito = lupo ? 'È un Lupo 🐺' : 'Non è un Lupo 👤';
          g.visioni[b.id] = lupo ? 'lupo' : 'innocente';
          io.to(socket.id).emit('visione', { nome: b.nome, lupo, testo: esito });
          scrivi(s, 'privato', 'visione', `${b.nome}: ${esito}`, { per: g.id });
          scrivi(s, 'spettatori', 'evento', `La Veggente ${g.nome} scruta ${b.nome}: ${esito}`);
        }
      }
    } else {
      if (s.voti[g.id]) return rispondi({ errore: 'Hai già votato.' });
      s.voti[g.id] = b.id;
    }
    rispondi({ ok: true });
    if (!avanzaSePronta(s)) aggiorna(s);
  });

  su('chat', (dati, rispondi) => {
    if (!attivo()) return;
    const s = stanza;
    const g = io_;
    const testo = pulisci(dati.testo, 300);
    if (!testo) return;
    if (inPartita(s) && !g.vivo) return rispondi({ errore: 'Gli spettatori non possono scrivere.' });
    let canale = 'villaggio';
    if (s.fase === 'notte') {
      if (g.ruolo !== 'lupo') return rispondi({ errore: 'Di notte il villaggio dorme.' });
      canale = 'branco';
    }
    const ora = Date.now();
    if (ora - g.ultimoMessaggio < 400) return rispondi({ errore: 'Vai piano: un messaggio alla volta.' });
    g.ultimoMessaggio = ora;
    scrivi(s, canale, 'chat', testo, { da: g.id, nome: g.nome });
    rispondi({ ok: true });
  });

  socket.on('disconnect', () => {
    try {
      if (attivo() && stanze.has(stanza.codice)) disconnesso(stanza, io_);
    } catch (e) {
      console.error('Errore alla disconnessione:', e);
    }
  });
});

server.listen(PORT, () => {
  console.log(`Lupus in Fabula è in ascolto sulla porta ${PORT}`);
});
