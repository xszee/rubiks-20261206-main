// Entry point for the Rubik's Cube solver (make.fun, 6 December 2026 run).
// Reads one scrambled cube per instance under the input directory and writes
// a solving move string per instance under the output directory.
//
// Layout: /input/<id>/cube.txt holds a 54-letter facelet string (Kociemba
// order, faces U R F D L B). This program writes /output/<id>/solution.txt
// holding the moves separated by single spaces, half-turn metric.
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';
import { solveAll, MOVE_NAMES } from './solver.mjs';

const IN_DIR = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const OUT_DIR = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';

const ids = readdirSync(IN_DIR).sort();
const cubes = new Map();
for (const id of ids) {
  cubes.set(id, readFileSync(join(IN_DIR, id, 'cube.txt'), 'utf8').trim());
}

const answers = solveAll(cubes);

for (const id of ids) {
  mkdirSync(join(OUT_DIR, id), { recursive: true });
  const seq = answers.get(id) ?? [];
  writeFileSync(
    join(OUT_DIR, id, 'solution.txt'),
    seq.map((m) => MOVE_NAMES[m]).join(' ') + '\n',
  );
}
