# Seven atoms · Proof sources and exact elicitation calculations

**A sharp cancellation bound for comparative probability on seven atoms**

The large search tree is generated from the included sources. The archive contains no precompiled Lean objects. Verification requires no credentials or AI service.

## Three ways to check the results

Run commands in the seven directory. For the second and third commands, use separate fresh copies. Either command creates a build directory and stops if one already exists.

| Command | Scope | Last success message |
| --- | --- | --- |
| `sh verify.sh sample` | Recompute the example, separating scores, class sizes, and the three sampling calculations in elicitation.txt using standard Python 3.9 or newer | Mixed-direction checks passed |
| `sh verify.sh quick` | Also check the supporting Lean sources including Partial, regenerate the certificates, traverse them with the independent C++ reader, test one corrupted leaf, and compare all hashes | QUICK_OK |
| `sh verify.sh full 4` | Also check all 2,624 modules in Lean and build the final theorems | FULL_OK |

**Use full for verification of the main theorem.** The quick run omits the expensive Lean replay of the tree. The sample output can be compared directly with elicitation.txt. Probabilities use integer counts and exact fractions. Decimal values are for display.

## Environment and outputs

Use a POSIX shell with python3. The two longer runs also require a C++17 compiler available as c++ with threading support and Lean 4.37.1. The lean-toolchain file selects this version under elan. If necessary, install it first with `elan toolchain install leanprover/lean4:v4.37.1`. The Lean code uses the bundled libraries. No mathlib checkout is needed. A first toolchain download may require network access.

Allow several gigabytes of free disk space for the generated tree and Lean objects. The final argument to full sets the number of concurrent module checks. Use 1 for a lower peak memory footprint. The limit for each module process is set by the Lean command line in replay.py. Run all commands with Python assertions enabled.

The script writes generated input files under build/cert, the digest list in build/cert.sha256, individual module logs in build/log and assembly logs in build. Inspect build/replay.log and build/Bridge.log to check the final stage. The manifest covers 2,624 module files and top.txt in lexicographic filename order. Its reference SHA-256 is

```
3710c46ada767496698ca7928b66f7768f9b8c1631756984e9596535add51acb
```

A byte mismatch stops the bundled script. Differences in compiler or platform behavior should be investigated before attributing differences to the mathematics. The manifest identifies the checked tree. The proof obligations are discharged by Lean.

## Guide to the evidence

- **Order and cancellation.** Begin with src/Paper.lean and src/Events.lean. F7.Paper.f_seven expresses the bound using distinct strict ordered event pairs with positive integer multiplicities. The lower-bound data and proof are in LowerData.lean and Lower.lean. The example is due to Conder and Slinko (2004).
- **Upper bound.** generator/gen.cpp produces the tree. The first lines document the token format. src/Check.lean and src/Els.lean contain the checking machinery. replay.py assembles Top.lean, then compiles Full.lean and Paper.lean. The final proof does not assume that the C++ search was correct. The independent traversal in direct.cpp should report 6,102,911 leaves. negative.py checks rejection of a modified leaf.
- **Probability representation.** src/BridgeCore.lean and src/Bridge.lean connect the score criterion with normalized probabilities. See F7.Audit.f7_normalized and the abstract functional argument. The numerical representation formalized here uses rational probabilities. The [research note](../RESEARCH-NOTE.md#definitions) explains the passage to real-valued probabilities. No concrete real-number library is imported.
- **Partial observations.** Partial.lean proves F7.Partial.exact_obstruction for the seven special direction classes in the example. F7.Partial.local_iff takes the upper bound as a parameter. The separate elicitation.py script checks the numerical sampling calculations for the order defined in the example.
- **Reference records.** reference/ contains the earlier replay table, certificate hashes, final axiom reports, supporting tests and the partial-record proof log. Elapsed times can vary across machines. The three standard Lean axioms reported for the bound are propext, Classical.choice and Quot.sound.

The records in reference/ are provided for comparison. A full run builds the proof anew from source.
