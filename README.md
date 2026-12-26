# Complete classification of flat edges of the planar first-passage percolation limit shape

[Peiwei Wu](https://orcid.org/0009-0008-3096-1669) and [Qian Peng](https://orcid.org/0009-0009-2486-2485)  
December 26, 2026 · Correspondence to [Qian Peng](mailto:qianpeng@student.unimelb.edu.au)

[Read the manuscript](main.pdf) · [LaTeX source](main.tex) · [Citation](CITATION.cff)

## Result

Give the undirected edges of the square lattice independent, identically distributed finite nonnegative times of law $\nu$. Assume $\nu(\{0\})<1/2$ and $\mathbb E Y^2<\infty$, where $Y$ is the minimum of four independent edge times. Write $a=\inf\operatorname{supp}\nu$ and $p=\nu(\{a\})$.

The limit shape has a nontrivial boundary segment exactly when $a>0$ and $p$ exceeds the north-east oriented bond threshold $\vec p_c$. In that case the maximal segments are

$$
\frac{1}{a}\big[(1-r_p,r_p),(r_p,1-r_p)\big]
$$

and its images under coordinate sign changes. Here $r_p$ is the limiting rightmost east-coordinate fraction on survival of the oriented cluster of minimum-time edges. At $p=1$ this gives the four sides of the diamond. At $p=\vec p_c$ the ball is strictly convex.

The proof first identifies contact with the diamond. It then rules out a separate supporting segment by comparing local changes to two constrained routes. The comparison permits ties and applies even when a minimizing route uses only minimum-time edges.

## Reproducibility

From this directory, run the finite checks with Python 3.8 or later. They use only the standard library.

```sh
python3 -I -B -W error verify.py
```

The script checks finite configurations and inequalities. The proof of the probabilistic estimates and the classification is in the manuscript.

To verify the distributed files, run the checksum check before rebuilding. To compile the self-contained source separately, use Tectonic.

```sh
shasum -a 256 -c SHA256SUMS.txt
mkdir -p build
tectonic --outdir build main.tex
```

The files are distributed under the [MIT License](LICENSE).
