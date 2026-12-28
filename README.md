# Cancellation bounds for comparative probability orders

**Jaewoo Lee** · [Research note](RESEARCH-NOTE.md) · Version 0.1.0 · 29 December 2026 (KST)

How many distinct event comparisons are needed to witness that a ranking is incompatible with every probability distribution? On seven atoms the worst case requires seven. On nine atoms it requires ten, or nine if the ranking admits weak probability scores. This separates the two thresholds in the Conder–Slinko conjecture. See the [research note](RESEARCH-NOTE.md) for the proof and the [nine-atom example](expected/order9.log) for all ten comparisons.

| Claim | Where to inspect it | How to check it |
| --- | --- | --- |
| $g(n)=n$ and $n\le f(n)\le n+1$ for every $n\ge 7$ | [General theorems](lean/Final.lean) | `sh verify.sh main` |
| $f(9)=10$, $g(9)=9$, refuting the joint conjecture | [Witness and conclusion](lean/CheckNine.lean) | `sh verify.sh main` |
| $f(7)=7$ | [Seven-atom theorem](seven/src/Paper.lean) | `(cd seven && sh verify.sh full 4)` |
| $f(n)=n+1$ for $9\le n\le 14$ | [Lean proofs](lean/Refute.lean) | `sh verify.sh full` |
| $f(n)=n+1$ for $9\le n\le 27$ | [Matrices](data/f_certificates.json) and [integer checks](checks/sweep.cpp) | `sh verify.sh numeric` and the matrix argument in the note |

The results for 15 through 27 rely on exact computation outside Lean. The bounds leave two possibilities at 8 and at every dimension from 28 onward. No priority claim is part of the verification.

## Reproduce the results

Run from the repository root with a POSIX shell and Python 3.9 or newer. Start with the nine-atom example.

```sh
sh verify.sh nine
```

This uses only the Python standard library. It recomputes the matrix inverses, reconstructs the [ranking of all 512 events](expected/ranking9.csv), checks the order axioms and tests the ten comparisons. The least probable event has rank 0.

For the remaining steps use a C++17 compiler supporting `__int128`. The Lean runs require Lean 4.37.1 with `leanchecker` on the path. The [toolchain](lean-toolchain) selects this version under elan. No external Lean packages are needed.

- `sh verify.sh numeric` adds the finite block checks and the integer sweep. It compares results byte for byte with [expected](expected/).
- `sh verify.sh main` adds a fresh build of [CheckNine](lean/CheckNine.lean) and its dependencies. It runs `leanchecker --fresh` and checks the reported axiom lists.
- `sh verify.sh full` also builds and replays [Refute](lean/Refute.lean). To limit peak memory, [split14.py](checks/split14.py) divides the nine dimension-14 reductions into smaller Lean proofs of the same statements. The generated files are in the build directory.
- The [seven-atom proof](seven/README.md) has a separate build. Its full check generates 2,624 certificate modules. Run it in a fresh copy with several GB of disk space. Use one worker in place of four for lower memory use.

Root checks write to a new directory under `build/` on each run. The seven-atom scripts use `seven/build/` and require that directory to be absent at the start of a quick or full run. To verify the source files on macOS, run `shasum -a 256 -c SHA256SUMS` at the repository root. On Linux, use `sha256sum -c SHA256SUMS`.

## Provenance and reuse

[Definitions and prior work](RESEARCH-NOTE.md#definitions) are part of the note. Claude and ChatGPT/Codex assisted with mathematical development, proof scripts, verification programs and writing. The files support reproducible checking without access to either service.

## Citation

Jaewoo Lee (2026). *Cancellation bounds for comparative probability orders*. Research note and verification materials, version 0.1.0. [GitHub repository](https://github.com/jaewoolee013/comparative-probability-cancellation).

Please include the commit identifier when reporting a verification run. [Citation metadata](CITATION.cff) is available for reference managers. This version has not been peer reviewed. No open-source license is specified.
