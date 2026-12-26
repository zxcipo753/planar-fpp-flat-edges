# Flat edges, facets and supporting planes in periodic first-passage percolation

[Peiwei Wu](https://orcid.org/0009-0008-3096-1669) and [Qian Peng](https://orcid.org/0009-0009-2486-2485)  
December 26, 2026 · Correspondence to [Qian Peng](mailto:qianpeng@student.unimelb.edu.au)

[Manuscript](main.pdf) · [LaTeX source](main.tex) · [Citation](CITATION.cff) · [Zenodo concept DOI](https://doi.org/10.5281/zenodo.25650424)

## Which flat pieces can occur?

Give the undirected edges of a periodic graph independent, identically distributed finite nonnegative times. Assume that the mass at zero is below the ordinary bond threshold. For deterministic endpoints the rescaled passage times converge in probability to a norm $\mu$. This definition needs no upper moment.

Write $a$ for the minimum of the support and $p$ for its mass. Every facet of the unit ball of $\mu$ is the convex hull of its points of contact with the lower bound from graph distance. On a proper periodic plane graph this identifies all maximal boundary segments. For a nonconstant law the boundary is $C^1$.

On the square lattice a flat edge occurs exactly when $a>0$ and $p$ exceeds the north-east oriented bond threshold. The four-edge minimum has to be integrable for the finite ordinary mean norm, and square-integrable for the almost sure uniform rooted shape theorem. These two moment criteria concern the square lattice.

## Nearest-neighbor lattices in dimension $d\ge 2$

There are no facets if $a=0$. When $a>0$ rescale times to $a=1$. Write $\Sigma_d=\{v\ge 0:\sum_i v_i=1\}$ and $K_d(p)=B_\mu\cap\Sigma_d$. Every supporting form at a contact $v\in K_d(p)$ is determined by

$$
\partial\mu(v)=\{g:\|g\|_\infty\le 1,\ g_i=1\text{ whenever }v_i>0\}.
$$

Every facet is a signed copy of $K_d(p)$ of affine dimension $d-1$. With $\pi_d$ the oriented bond threshold for steps $+e_i$, the possibilities are as follows.

| Minimum atom | Contact in the positive orthant | Full facets |
| --- | --- | --- |
| $p<\pi_d$ | Empty | None |
| $p>\pi_d$ | Contains a translated simplex of dimension $d-1$ | One per orthant |
| $p=\pi_d$, $d=2$ or $d\ge 8$ | The barycenter alone | None |
| $p=\pi_d$, $3\le d\le 7$ | Singleton or a set of dimension $d-1$ by (33) | None or one per orthant, unresolved |

The general question of segments wholly off contact in faces of dimensions $1,\ldots,d-2$ remains open here. The threshold estimate is $d\pi_d=1+1/(2d^2)+O(d^{-3})$ for the positive-coordinate model.

## Reading guide

Sections 2–4 construct the norm and analyze the plane graph. Section 5 gives finite tests for contact, proves the normal formula by resampling one slab, and compares two opening probabilities one layer at a time. Section 6 proves the periodic facet theorem. Sections 7–8 count distinct oriented endpoints at criticality. Section 9 describes the two open questions.

[Wentao Li and ChatGPT, Theorem 1.1](https://github.com/VictorLiwentao/proofatlas-research-notes/blob/470946cee7a9cc968f03a8a13620734c734a8cea/problems/439/flat-faces.tex#L35-L65) state the square-lattice classification and differentiability under the classical four-edge second moment in a draft dated December 11, 2026, [committed December 12](https://github.com/VictorLiwentao/proofatlas-research-notes/commit/470946cee7a9cc968f03a8a13620734c734a8cea). The present proofs are independent of that draft.

## Reproducibility

Run the following from this directory with Python 3.8 or later and Tectonic. The source includes the figures and bibliography. The checks require only the Python standard library and the adjacent source.

~~~sh
shasum -a 256 -c SHA256SUMS.txt
python3 -I -B -W error verify.py
mkdir -p build
tectonic --outdir build main.tex
~~~

The [verifier](verify.py) reads the tolerance $\epsilon=2^{-14}$ from Section 7 and evaluates the rational inequalities in Section 8. It checks finite graph constructions, exact Bernoulli comparisons and the one-layer inequality. Some of the first 28 groups test auxiliary planar price and translated-path examples. The directed suite also includes auxiliary walk-transport tests.

To see why the slab proof uses a strict gain, the program enumerates all $2^{20}$ bond arrays for a two-layer slab with one step on each side. It tests two linear scores and both lexicographic tie rules for the virtual path. Above the penalty every new maximizer must pay inside the slab. At equality some maximizers escape. The program also compares the 25 coefficients of the corresponding probability bound in each example. The limiting arguments are proved in the manuscript.

## Citation

~~~bibtex
@unpublished{WuPengFlatEdges,
  author = {Wu, Peiwei and Peng, Qian},
  title  = {Flat edges, facets and supporting planes in periodic first-passage percolation},
  year   = {2026},
  note   = {Preprint, version 2.0.0},
  url    = {https://github.com/zxcipo753/planar-fpp-flat-edges}
}
~~~

The [concept DOI](https://doi.org/10.5281/zenodo.25650424) covers the series. The [original planar release](https://doi.org/10.5281/zenodo.25650425) has its own DOI.

Distributed under the [MIT License](LICENSE).
