# The dependence on the number of paths in even theta graphs

[![Verify the article package](https://github.com/king-tero/even-theta-path-dependence/actions/workflows/verify.yml/badge.svg)](https://github.com/king-tero/even-theta-path-dependence/actions/workflows/verify.yml)
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25539100.svg)](https://doi.org/10.5281/zenodo.25539100)

**Bernardo Quintero** · [ORCID 0009-0001-4667-150X](https://orcid.org/0009-0001-4667-150X) · **DOI (v2):** [`10.5281/zenodo.25539100`](https://doi.org/10.5281/zenodo.25539100) · **certXiv:** [certxiv:2612.00162](https://certxiv.org/abs/certxiv:2612.00162)

[Article and appendix](theta.pdf) · [LaTeX](theta.tex) · [Claim map](validation/claims.json) · [Formal statements](validation/report/statements.txt) · [Verification](validation/README.md)

How many edges force two vertices to be joined by $t$ internally disjoint paths, each of length $\ell$? [Bukh and Tait](https://arxiv.org/pdf/1804.10014#page=2) left open whether their upper bound is tight for even lengths. Theorem 1 rules this out for every even $\ell\ge4$. For each such fixed length, uniformly in $2\le t\le n$,

$$
\operatorname{ex}(n,\Theta_{\ell,t})
=O_\ell\left(\sqrt t\, n^{1+1/\ell}
+t^{\ell/(\ell+1)} n^{1+1/(\ell+1)}\right).
$$

For $t$ large and then $n$ sufficiently large in terms of $t$, the following powers of $t$ multiply $n^{1+1/\ell}$.

| Length $\ell$ | Bukh–Tait lower | Here | Bukh–Tait upper | Here |
|---|---:|---:|---:|---:|
| 4 | $1/4$ | $3/8$ | $3/4$ | $1/2$ |
| 6 | $1/6$ | $5/18$ | $5/6$ | $1/2$ |
| 8 | $1/8$ | $7/32$ | $7/8$ | $1/2$ |
| 10 | $1/10$ | $9/50$ | $9/10$ | $1/2$ |
| 12 | $1/12$ | $11/72$ | $11/12$ | $1/2$ |

The lower power is $2(\ell-1)/\ell^2$ for large fixed $t$. The optimal dependence in this regime remains open. For each fixed even $\ell\ge4$ and a sufficiently large constant $A_\ell$, Corollary 3 determines the order $\sqrt t\,n^{1+1/\ell}$ throughout $A_\ell\log n\le t\le n^{2/(\ell(\ell-1))}$. In the first case, Section 4 uses a parity argument for pairs of paths. In the other case, Section 5 compares six-cycle labels and bounds the number of prefixes of paths with a specified set of possible detour lengths.

## Version history

The [first version](https://doi.org/10.5281/zenodo.25526856), also listed as [certxiv:2612.00162](https://certxiv.org/abs/certxiv:2612.00162), proved the lower bounds and improved the upper powers at lengths four and six. The present revision gives a general upper bound and extends the matching estimates to all even lengths at least four. The archived identifiers refer to the first version.

## Formal scope

Lean 4.34.1 verifies **Lemma 16**, the projection lemma. [Theta.copy_bound](lean/Theta/Bound.lean) covers both endpoint parts of a bipartite incidence relation. The [14 declarations](validation/targets.txt) include this theorem and its supporting results. Appendix A explains how the definitions encode paths and girth.

Theorems 1 and 2, Corollary 3 and Lemmas 4–15 and 17 have written proofs. These include the counting arguments for the upper bounds and the existence of the starting graphs in the lower bounds. The [verification guide](validation/README.md) describes the proof export, external checks and negative controls.

## Verification and typesetting

The default [workflow](.github/workflows/verify.yml) checks the files, claim map and proof inventory without a Lean build. A manual run can also rebuild the sources. From the project root, use GNU coreutils or the macOS command `shasum -a 256 -c SHA256SUMS` to check the files. To typeset the article use pdfLaTeX with Latin Modern, the AMS packages, geometry, microtype and hyperref.

~~~sh
sha256sum --strict -c SHA256SUMS
export SOURCE_DATE_EPOCH=1797897600
for pass in 1 2 3; do
  pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error theta.tex || exit 1
done
~~~

The checksums identify the distributed files. Different font or TeX versions can change the PDF bytes.

## Citation and license

See [CITATION.cff](CITATION.cff) and the [Apache 2.0 license](LICENSE).

The author used AI in the research, Lean formalization, verification and writing of this work.
