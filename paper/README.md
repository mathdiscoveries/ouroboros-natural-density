# Programs of the paper

These are the programs of the paper, with the files they read and write. The Lean proofs are in the folder above and do not use them.

| Program | What it does | Named in | Time |
| --- | --- | --- | --- |
| `paper/compute.py` | Hermetic exact computation script for ouroboros-natural-density. | Sections 4, 7 | 1 s |
| `paper/ouropen_emit.py` | Record computed values for the paper. | not named in the text | used by `compute.py` |

## What rests on a program

The paper's list of its claims ties no statement to a program.

## How to run

Go to the folder of a program and start it there with `python3`. The programs with a time were run so, in a fresh copy without their recorded output. They ended without an error and gave the recorded text files here again byte for byte.
The Python import scan found no third-party imports.

`compute.py` looks for the Lean files in a folder `lean`. Before you start it, run `ln -s . lean` in the main folder of this repository.

## Copies with changes

Read by `compute.py`:

- `local-replay.json`: a copy; only the local Lean replay outcome is supplied. The build log remains private. This records the four required checks described in the paper. The separate advisory lean4lean run exited nonzero. SHA-256 of the original: `8ab602e416a6b848f0a591943352a26554d86748566f6adc8f56c1b8ef353f34`; of this copy: `ead2168ab427cac88aa00edcda2aacf392196c3477a0ca2c1157b5af06dc316d`.
- `bibliography-depths.json`: a copy; only the citation keys and reading depths used in the count are included. SHA-256 of the original: `62d5f53b5df249a04e36320c753d0e3591de269ad3e2efb77578f6ab40c91abf`; of this copy: `4f4cd0e96859a8e232c12813cd1d7ed6e335cf6b7adb8795623d0b27ce346da8`.

Programs supplied with changes:

- `compute.py`: a copy; reads the local replay summary and bibliography counts from the two public inputs. The numerical checks are unchanged. SHA-256 of the original: `31bdd118d18f8d7da4d9fdbbc299b00f70290620001fd0b2a9b1692c19cb7caf`; of this copy: `106e80c24289a361f1bb578f8717a9c9a2e37da15d1a911b563686191c362511`.

These files belong to the edition 2026-12-27-v7 of the paper.

## Checksums

`SHA256SUMS` covers the files in this folder and its subfolders except this `README.md` and `SHA256SUMS` itself. Check them here with `shasum -a 256 -c SHA256SUMS`. These files are copies that differ from the originals the paper was built with:

- `numbers.json`: the name of the file format is neutral and notes of the build are left out. SHA-256 of the original: `e9916d1aab1a0588d18866b22a8ab9b7ee76fa332e3d2f4ad645b322421d115d`; of this copy: `60d4456f85d2f4ebd2396757eb475f2085e0f5e123bdb6b864cb5332a20ff806`.
- `ouropen_emit.py`: internal names in comments and messages are neutral, and the output always goes beside the script. Also, the description explains local file access. SHA-256 of the original: `f5a947a8a647e84e2a21dee47c8337de977d36fbbb3e87255c241f7c8753f99d`; of this copy: `e46084afd6a7709245362cf87a8d4a1d521dc233348d2c63a7a5fe151cdf1d5c`.
- `receipt.json`: the record as the Lean package here holds it. SHA-256 of the original: `b7de276822655326cd3447c82a0486f9be780546707e6b020c4a6ee893f903de`; of this copy: `e7f563b82f32bdf49f47ddfbb6ccbbaa6ed0a81877e7fc96467cdb0b6691411c`.
- `trust-boundary.json`: internal keys are left out and files are named as they lie in this folder; the checksums inside it are those of the originals; a witness that the Lean receipt of this package lists as checked is marked `verified`; the original has `pending_replay` there. SHA-256 of the original: `3965e72aaa5f1ed9e05b40de12e8f583d5fa6ccacdfe4e5d06694c4cda3b7b95`; of this copy: `1ba7035178f5d79dca22e8f3a49eba8c088f91c42717b765f23a6a392a4a575c`.
