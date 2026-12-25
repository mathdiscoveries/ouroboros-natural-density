# Programs of the paper

These are the programs of the paper, with the files they read and write. The Lean proofs are in the folder above and do not use them.

| Program | What it does | Named in | Time |
| --- | --- | --- | --- |
| `paper/figures/make_hero_graphic.py` | Page-1 hero banner, drawn at 1:1 print scale (6.42 in x 1.72 in, 300 DPI). | not named in the text | 18 s |
| `paper/figures/make_orbit_descent_profiles.py` | Empirical orbit-descent profiles on 1 <= n <= 10^5 (3.45 in x 2.15 in, 300 DPI). | not named in the text | 7 s |

## What rests on a program

The paper's list of its claims ties no statement to a program.

## How to run

Go to the folder of a program and start it there with `python3`. The programs with a time were run so, in a fresh copy without their recorded output. They ended without an error and gave the recorded text files here again byte for byte. Pictures were not compared: they, their file sizes and their checksums depend on the drawing library.
They need Python 3 and matplotlib.

## Files that the paper promises

"sanity suite, axiom receipt, manuscript sources"

- `hughes-article.cls`: a copy; the comments in the source are taken out. SHA-256 of the original: `1ed7fd9c5d768b42d0d49806dc541fffa729388d67b1f70606a6b23473b832da`; of this copy: `52069720c10705a9b5dabaedb354ccbc4862aca5ab9d812f6247fbb7f4920575`.
- `figures/discovery_architecture.png`: the original.
- `figures/hero_graphic.png`: the original.
- `figures/orbit_descent_profiles.png`: the original.
- `hughes-ouroboros-natural-density-draft3-ams.tex`: a copy; the comments in the source are taken out. SHA-256 of the original: `975d09472ead10d8c23f4304f7fc0a4b58e6df6b959ebbbea0e558202daa5573`; of this copy: `716a17da0c306fc52bf22f8c275425ce146f402687a5e88f050c139f3cfee100`.
- `hughes-ouroboros-natural-density-draft3-dossier.tex`: a copy; the comments in the source are taken out. SHA-256 of the original: `81774c7b7ad7dcd55e84964330458485dba90713586d0a453b4488a60d893f96`; of this copy: `ba03b452d336c9551ee5aaff8dc1ca94ae12948a978d082363bd913af5c7779a`.
- `hughes-ouroboros-natural-density-draft3.tex`: a copy; the subject in the page head is the one that the online PDF shows; the comments in the source are taken out. SHA-256 of the original: `814054d140861452fbf6ae13feb22c6b66b40a6ec9fd3663ecbc8d41bb3343a0`; of this copy: `3da2b0845da06a25e08f8e3986b59809ab8880034cceb14df64899c9c692a2cb`.
- `numbers.gen.tex`: a copy; the comments in the source are taken out. SHA-256 of the original: `6410691e9282911af4377bdebe2e0ac1849dae8513f22875a473eaf20bf0b625`; of this copy: `d303deedf031d00c63be417e9b4f9333f8ce0d041c8e4721220dffee175f2282`.
- `trust-boundary.gen.tex`: a copy; the comments in the source are taken out. SHA-256 of the original: `5e5e248582b5c87e5c136a2f9db729a7d7e8353861344735c1e6b05f5a03002a`; of this copy: `9f9df87dc7094c0a65de5c53336a386b5cc73fdb33a0e797b6743a3dc91b5df1`.

"figure scripts, checked-reference log"

- `references-checked.md`: a copy; a remark on three works by others, which the paper does not make, is taken out. SHA-256 of the original: `b03d6c62b14a13d9359c6cae133a37c3979deb75cbfedb00dbe73b9df7881139`; of this copy: `4538da8d2556f5269d2f0551ae8f9ed243d29432b9bc6c8ac5cec1bb8540d8db`.

The numbers in `numbers.json` were written by the Python program "compute" that the paper names. It is not here. It reads our own record of a run of the Lean checker, and that record is not public. The program counts declarations and checks records of the Lean build; the build in the folder above shows the same without it.

These files belong to the edition 2026-12-21-v6 of the paper.

## Checksums

`SHA256SUMS` lists every file here; check with `shasum -a 256 -c SHA256SUMS`. These files are copies that differ from the originals the paper was built with:

- `numbers.json`: the name of the file format is neutral and notes of the build are left out. SHA-256 of the original: `81b31c36a9b3912d2d350e9d22a52fbf9cab35ea52e573091d08f0858247f719`; of this copy: `9bd894f021902c4490a0e0bf7d19a0912e21bce91273963a719ddbf90e0704a7`.
