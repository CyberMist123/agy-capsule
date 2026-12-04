// cyberlink fork: bridge to the separate agy-heartbeat plugin.
// Reads its state.json for the chat-box heartbeat capsule and turns clicks in
// the composer into agy-heartbeat inbox commands. agy-heartbeat owns all timing
// and state; this file never writes state.json.
import { mkdirSync, readFileSync, renameSync, statSync, writeFileSync } from 'node:fs';
import { homedir } from 'node:os';
import { join } from 'node:path';

const CONFIG = join(homedir(), '.gemini', 'config');
const STATE_DIR = join(CONFIG, 'agy-heartbeat');
const STATE_FILE = join(STATE_DIR, 'state.json');
const INBOX_DIR = join(STATE_DIR, 'inbox');
const PLUGIN_DIR = join(CONFIG, 'plugins', 'agy-heartbeat');
const ID_RE = /^[0-9a-zA-Z_-]{8,64}$/;
const DEFAULTS = { intervalSec: 195, maxTicks: 8, minContextTokens: 30000, autoBreakEven: true };

// Same formula as agy-heartbeat's calcBreakEvenTicks; only used while the
// heartbeat is off (when on, agy-heartbeat publishes its own live numbers).
export function breakEvenTicks(contextTokens) {
  const c = Math.max(0, Number(contextTokens) || 0);
  if (c < 10000) return 2;
  return Math.max(2, Math.floor(c / (2500 + 0.05 * c)));
}

export function createHeartbeatBridge({ stateFile = STATE_FILE, inboxDir = INBOX_DIR, pluginDir = PLUGIN_DIR, now = Date.now } = {}) {
  let cache = { mtimeMs: -1, data: null };
  let installed = { at: 0, value: false };

  const isInstalled = () => {
    if (now() - installed.at > 10_000) {
      installed = { at: now(), value: !!statSync(pluginDir, { throwIfNoEntry: false })?.isDirectory() };
    }
    return installed.value;
  };
  const readState = () => {
    const st = statSync(stateFile, { throwIfNoEntry: false });
    if (!st) return { defaults: {}, sessions: {} };
    if (st.mtimeMs === cache.mtimeMs && cache.data) return cache.data;
    try {
      cache = { mtimeMs: st.mtimeMs, data: JSON.parse(readFileSync(stateFile, 'utf8')) };
    } catch {
      // Mid-write: keep the previous snapshot.
      return cache.data || { defaults: {}, sessions: {} };
    }
    return cache.data;
  };

  function view(convId, contextTokens = 0) {
    if (!convId || !ID_RE.test(convId) || !isInstalled()) return null;
    const st = readState();
    const d = { ...DEFAULTS, ...(st.defaults || {}) };
    const s = st.sessions?.[convId] || {};
    const enabled = s.enabled === true;
    const mode = s.mode === 'watch' ? 'watch' : 'cache';
    const capMode = s.capMode === 'auto' || s.capMode === 'manual' ? s.capMode : (d.autoBreakEven ? 'auto' : 'manual');
    const maxTicks = Math.max(1, Math.min(30, Number(s.maxTicks || d.maxTicks) || 8));
    const live = enabled && s.live && typeof s.live === 'object' ? s.live : null;
    const ctx = Number(live?.ctx) || Number(contextTokens) || 0;
    const breakEven = Number(live?.breakEven) || breakEvenTicks(ctx || 150000);
    const effectiveMax = Number(live?.effectiveMax)
      || (mode === 'cache' && capMode === 'auto' ? Math.min(30, breakEven) : maxTicks);
    return {
      convId,
      enabled,
      mode,
      capMode,
      intervalSec: Math.max(60, Number(s.intervalSec || d.intervalSec) || 195),
      maxTicks,
      breakEven,
      effectiveMax,
      ticks: Number(s.ticks) || 0,
      ctx,
      minCtx: Number(d.minContextTokens) || 0,
      lastActiveMs: Number(live?.lastActiveMs) || 0,
      running: live?.running === true,
      standby: live?.standby === true,
      statusNote: typeof s.statusNote === 'string' ? s.statusNote.slice(0, 200) : '',
    };
  }

  // Whitelisted commands only: the renderer is page-controlled input.
  function command(cmd) {
    if (!cmd || typeof cmd !== 'object' || !ID_RE.test(String(cmd.convId || ''))) return false;
    let ev;
    if (cmd.type === 'ping') ev = { type: 'ping', convId: cmd.convId };
    else if (cmd.type === 'set') {
      ev = { type: 'set', convId: cmd.convId };
      if (typeof cmd.enabled === 'boolean') ev.enabled = cmd.enabled;
      if (cmd.mode === 'cache' || cmd.mode === 'watch') ev.mode = cmd.mode;
      if (cmd.capMode === 'auto' || cmd.capMode === 'manual') ev.capMode = cmd.capMode;
      if (Number.isFinite(cmd.intervalSec)) ev.intervalSec = Math.max(60, Math.min(600, Math.round(cmd.intervalSec)));
      if (Number.isFinite(cmd.maxTicks)) ev.maxTicks = Math.max(1, Math.min(30, Math.round(cmd.maxTicks)));
      if (Object.keys(ev).length === 2) return false;
    } else return false;
    mkdirSync(inboxDir, { recursive: true });
    const name = `${now()}-${Math.floor(Math.random() * 1e6).toString().padStart(6, '0')}`;
    const tmp = join(inboxDir, name + '.tmp');
    writeFileSync(tmp, JSON.stringify(ev), 'utf8');
    renameSync(tmp, join(inboxDir, name + '.json'));
    return true;
  }

  return { view, command };
}
