# The dependence on the number of paths in even theta graphs

[![Verify the article package](https://github.com/king-tero/even-theta-path-dependence/actions/workflows/verify.yml/badge.svg)](https://github.com/king-tero/even-theta-path-dependence/actions/workflows/verify.yml)
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25526856.svg)](https://doi.org/10.5281/zenodo.25526856)

**Bernardo Quintero** · [ORCID: 0009-0001-4667-150X](https://orcid.org/0009-0001-4667-150X) · **DOI:** [`10.5281/zenodo.25526856`](https://doi.org/10.5281/zenodo.25526856) · **certXiv:** [certxiv:2612.00162](https://certxiv.org/abs/certxiv:2612.00162)

[Article and appendix](theta.pdf) · [LaTeX](theta.tex) · [Claim map](validation/claims.json) · [Formal statements](validation/report/statements.txt) · [Verification](validation/README.md)

How many edges in an $n$-vertex graph force two vertices to be joined by $t$ internally disjoint paths of length four? The order is $\sqrt{t}\,n^{5/4}$ whenever $A\log n\le t\le n^{1/10}$ for a sufficiently large absolute $A$.

[Bukh and Tait](https://doi.org/10.1017/S0963548320000012) asked to close the gap for even lengths. For $t$ large, then $n$ sufficiently large in terms of $t$, these are the powers of $t$ multiplying $n^{1+1/\ell}$.

| Length $\ell$ | Earlier lower | Here | Earlier upper | Here |
|---|---:|---:|---:|---:|
| 4 | $1/4$ | $3/8$ | $3/4$ | $1/2$ |
| 6 | $1/6$ | $5/18$ | $5/6$ | $2/3$ |

The lower power increases from $1/\ell$ to $2(\ell-1)/\ell^2$ for every fixed even $\ell\ge4$. The large fixed-$t$ gaps remain open. For $t\ge A_\ell\log n$ up to $n$, a different construction gives a lower bound of order $\sqrt{t}\,n^{1+1/\ell}+tn$.

For length four the upper bound is $O(\sqrt t\,n^{5/4}+t^3n)$ throughout $2\le t\le n$. For length six the bound $O(t^{2/3}n^{7/6})$ holds for $2\le t\le n^{1/15}$. Section 4 explains why copying both sides of the earlier construction can create the forbidden paths, and proves a projection lemma for copying one side.

## Formal scope

Lean 4.34.1 verifies **Lemma 11**, the projection lemma. [Theta.copy_bound](lean/Theta/Bound.lean) covers both endpoint parts of a bipartite incidence relation. The [14 declarations](validation/targets.txt) include this theorem and its supporting results. Appendix A explains how the definitions encode paths and girth.

Theorems 1–3, Lemmas 4–10 and 12, Claim 3.1 and Proposition 3.2 have written proofs. These include the counting arguments for the upper bounds and the existence of the starting graphs in the lower bounds. The [verification guide](validation/README.md) describes the proof export, external checks and negative controls.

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
