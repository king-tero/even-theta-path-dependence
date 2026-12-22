# Verification from source

[Article and appendix](../theta.pdf) · [Claim map](claims.json) · [Formal statements](report/statements.txt) · [Theorem list](targets.txt) · [Coverage](report/coverage.log) · [Build](report/build.log)

**Scope.** The 14 targets prove Lemma 11 and its supporting results. Theorems 1–3, Lemmas 4–10 and 12, Claim 3.1 and Proposition 3.2 are proved in the paper. The main declaration is `Theta.copy_bound`. Appendix A explains the direct incidence-relation model.

The formalization uses Lean 4.34.1 with Mathlib pinned by [lake-manifest.json](../lean/lake-manifest.json). The commands below start in the extracted directory containing `lean/` and `validation/`. Bash 4 or newer, Git, Elan, GNU coreutils, Python 3, zstd, standard build tools and a stable Rust toolchain with Cargo are needed for the full procedure. First use requires a network connection for dependencies.

~~~sh
sha256sum -c SHA256SUMS
(cd lean && lake exe cache get && lake build)
(cd lean && lake env lean -DautoImplicit=false -DwarningAsError=true Checks.lean)
(cd lean && lake env lean -DautoImplicit=false -DwarningAsError=true Statements.lean | cmp ../validation/report/statements.txt -)
(cd lean && lake env leanchecker --fresh -v Theta)
~~~

`Statements.lean` prints the type information and the three generated auxiliary definitions used by `walk` and `reduce`. The local linter setting permits printing the generated matcher by name. It does not affect any proof.

The following commands export the proofs and run three external checkers on the same file. A final comparison also checks that the generated file matches the included compressed object after decompression.

~~~sh
bash validation/build.sh . tools
bash validation/check.sh . tools results
bash validation/model.sh tools results
(cd results && sha256sum -c ../validation/export.sha256)
zstd -dc validation/r40.ndjson.zst | cmp results/r40.ndjson -
~~~

The scripts pin the revisions of [lean4export](https://github.com/leanprover/lean4export/tree/076e8e57707e813375e8f9da8bf989799ace9680), [con-ron](https://github.com/leanprover/con-ron/tree/204009c7a601a060ccbbfb5c823013f36bf48591), [Nanoda](https://github.com/ammkrn/nanoda_lib/tree/7aa17cf6d5aca6a298db935f5a317076db2d1e25) and [con-leche](https://github.com/leanprover/con-leche/tree/2605918cd2ebcb897eb357b29d3a3b7f8298a31e). Let Elan choose 4.37.0 for the last checker and its [model theorem](report/model-proof.log). The project and exporter use 4.34.1.

## Recorded results

The export contains the proof bodies of all 14 named targets and their dependencies. Its only axioms are `propext`, `Classical.choice` and `Quot.sound`. [Con-ron](report/con-ron.log) and [con-leche](report/con-leche.log) accepted 4,064 declarations each. The [direct check on compiled modules](report/olean.log) used the same roots. [Nanoda](report/nanoda.log) checked 4,481 declarations. The counts use different conventions.

The 4,064 records comprise 181 inductive groups, 1,542 definitions, 2,332 theorems, three axioms, four quotient primitives and two opaque declarations with bodies (`String.Internal.append` and `Lean.opaqueId`). Counting 234 constructors and 183 recursors separately gives 4,481 declarations. [Nanoda’s configuration](nanoda.json) enables its natural-number and string extensions and treats unlisted axioms as errors. [The inventory script](coverage.py) checks the format, numbering, safety fields, proof presence and named targets. The external checkers check the types of the proof terms.

Con-ron is a Rust port of con-leche and shares part of its design. For context see the [Lean reference](https://lean-lang.org/doc/reference/latest/External-Kernels/).

For the negative controls, [negative.py](negative.py) replaces the proof term of `Theta.common_unique` with its type in a separate small export. All three accepted the unmodified control and rejected the change. See [con-ron](report/wrong-ron.log), [con-leche](report/wrong-leche.log) and [Nanoda](report/wrong-nano.log).

Proof checking addresses the stated formal propositions. Readers should also check that these definitions, hypotheses and quantifiers express the intended mathematical problem.
