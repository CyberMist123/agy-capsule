import test from 'node:test';
import assert from 'node:assert/strict';
import { mkdtempSync, mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { tmpdir } from 'node:os';
import { join } from 'node:path';
import { breakEvenTicks, createHeartbeatBridge } from '../agy-capsule/sidecars/agy_capsule/heartbeat_bridge.mjs';

const ID = '11111111-2222-4333-8444-555555555555';
function setup(state) {
  const dir = mkdtempSync(join(tmpdir(), 'hb-bridge-'));
  const pluginDir = join(dir, 'plugin');
  mkdirSync(pluginDir);
  const stateFile = join(dir, 'state.json');
  if (state) writeFileSync(stateFile, JSON.stringify(state));
  const inboxDir = join(dir, 'inbox');
  return { inboxDir, bridge: createHeartbeatBridge({ stateFile, inboxDir, pluginDir }) };
}

test('break-even grows with context instead of stopping at 8', () => {
  assert.equal(breakEvenTicks(30000), 7);
  assert.equal(breakEvenTicks(100000), 13);
  assert.equal(breakEvenTicks(200000), 16);
});

test('view: off session uses own context for the auto cap; on session uses live numbers', () => {
  const { bridge } = setup({ defaults: { autoBreakEven: true }, sessions: {} });
  const off = bridge.view(ID, 100000);
  assert.equal(off.enabled, false);
  assert.equal(off.capMode, 'auto');
  assert.equal(off.effectiveMax, 13);

  const { bridge: on } = setup({ defaults: {}, sessions: { [ID]: { enabled: true, ticks: 2, capMode: 'manual', maxTicks: 5,
    live: { ctx: 50000, breakEven: 10, effectiveMax: 5, lastActiveMs: 123 } } } });
  const v = on.view(ID, 999999);
  assert.deepEqual([v.ctx, v.breakEven, v.effectiveMax, v.ticks, v.lastActiveMs], [50000, 10, 5, 2, 123]);
});

test('view is null without the heartbeat plugin or a conversation id', () => {
  const bridge = createHeartbeatBridge({ stateFile: join(tmpdir(), 'none.json'), inboxDir: tmpdir(), pluginDir: join(tmpdir(), 'no-such-plugin-dir') });
  assert.equal(bridge.view(ID, 0), null);
  assert.equal(setup({}).bridge.view('', 0), null);
});

test('command writes only whitelisted, clamped fields to the inbox', () => {
  const { bridge, inboxDir } = setup({});
  assert.equal(bridge.command({ type: 'set', convId: ID, enabled: true, intervalSec: 5, maxTicks: 99, capMode: 'auto', evil: 'x' }), true);
  assert.equal(bridge.command({ type: 'ping', convId: ID }), true);
  assert.equal(bridge.command({ type: 'wake', convId: ID, message: 'hi' }), false);
  assert.equal(bridge.command({ type: 'set', convId: '../x' , enabled: true }), false);
  assert.equal(bridge.command({ type: 'set', convId: ID }), false);
  const files = readdirSync(inboxDir).sort();
  assert.equal(files.length, 2);
  assert.ok(files.every(f => f.endsWith('.json')));
  const events = files.map(f => JSON.parse(readFileSync(join(inboxDir, f), 'utf8')));
  assert.deepEqual(events.find(e => e.type === 'set'), { type: 'set', convId: ID, enabled: true, capMode: 'auto', intervalSec: 60, maxTicks: 30 });
  assert.deepEqual(events.find(e => e.type === 'ping'), { type: 'ping', convId: ID });
});
