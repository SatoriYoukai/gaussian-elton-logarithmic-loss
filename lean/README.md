# A counterexample to the two-parameter Gaussian Elton inequality

This Lean 4 project gives a negative answer to [Naor, Question 104](https://arxiv.org/pdf/2112.11523v5#page=53). We read the undefined upper limit $m$ in the Gaussian sum as $n$, the number of vectors, consistent with the [preceding formulas (158)–(161)](https://arxiv.org/pdf/2112.11523v5#page=52).

## Theorems

For every $c>0$, there exist a positive integer $n$, a real $0<\delta<1$, unit vectors $x_i$ in a real Banach space and independent standard real Gaussian variables $g_i$ with

$$
\mathbb E \Big\|\sum_{i=1}^n g_i x_i\Big\|\ge \delta n.
$$

For these data there is no triple $0<s,t\le 1$, $J\subseteq\{1,\ldots,n\}$ satisfying all three bounds

$$
t\sqrt s\ge c\delta,\qquad |J|\ge sn,\qquad
\Big\|\sum_{i\in J}a_i x_i\Big\|\ge t\sum_{i\in J}|a_i|
\quad\text{for every }a\in\mathbb R^n.
$$

Import `Elton` via [Elton.lean](Elton.lean). The selection predicate and the three principal theorems are in [Main.lean](Elton/Main.lean).

| Declaration | Meaning |
| --- | --- |
| `Elton.Selection` | One triple meets all three bounds, with the required ranges for $s,t$. |
| `Elton.gaussian_path_norm` | The expected norm is $\gamma(1+L/2)2^L$ for any realization of the independent standard Gaussian family. |
| `Elton.counterexample` | For each proposed $c>0$, there are witnesses for all the data, including a probability space, and no such triple exists. |
| `Elton.no_universal_constant` | The implication in Question 104 admits no uniform positive constant. |

The index type `Fin n` labels vectors from $0$ to $n-1$. A `Finset (Fin n)` represents an arbitrary subset. The spaces and probability spaces are in Lean's `Type` universe, which already contains the counterexamples. The expectation is a Bochner integral of a real-valued norm. Each scalar variable has law `gaussianReal 0 1`, with mean zero and variance one, and `iIndepFun` expresses joint independence. Mathlib's `HasLaw` includes almost-everywhere measurability. The witnesses in `gauss_exists` come from `ProbabilityTheory.exists_iid`, which supplies measurable coordinates. The expectation formula applies to every such family.

## Proof guide

1. [Basic](Elton/Basic.lean) identifies the $4^L$ leaves with integers in base four. The level-$j$ ancestor keeps the $j$ least significant digits, so the ancestor map is reduction modulo $4^j$. [Weights](Elton/Weights.lean) proves that the total weight from level $q$ through level $L$ is $2^{-q}$.
2. [Tree](Elton/Tree.lean) uses two nested finite $\ell_1$ sums, one over levels and one over nodes in a level. Each vector has a single weighted coordinate per level. The file proves normalization, the norm formula for every linear combination and the distance estimate for two paths sharing their initial levels.
3. [Gaussian](Elton/Gaussian.lean) supplies independent standard Gaussians in every dimension. For each block $S$, it proves integrability and the identity $\mathbb E|\sum_{i\in S} g_i|=\gamma\sqrt{|S|}$, where $\gamma=\mathbb E|g_1|>0$. [Expectation](Elton/Expectation.lean) counts $4^{L-j}$ leaves per level-$j$ node and sums the block moments. This step needs no independence between different levels.
4. [Selection](Elton/Selection.lean) takes the least $q$ such that $|J|\le 4^q$. If $q>0$, two selected leaves agree through level $q-1$. Testing the lower norm bound on their difference gives $t\le 2^{-q}$. For $q=0$ this follows from $t\le1$. In both cases $t\sqrt s\,2^L\le1$.
5. [Main](Elton/Main.lean) chooses $L$ large enough for $2/c<2^L$ and $2/c\le\gamma(1+L/2)$. With $\delta=(2/c)/2^L$ the expected norm is at least $\delta n$ while $c\delta\,2^L=2$. This contradicts the preceding upper bound.

The paper takes $\delta$ equal to the expected norm divided by $n$. The smaller threshold above suffices for Question 104. The formalization uses positivity of $\gamma$ and leaves its evaluation as $\sqrt{2/\pi}$ to the paper. The formalization covers the Gaussian counterexample to Question 104. It does not cover the paper's alternative argument via infratype, sharpness of the subset bounds, the random-sign version, the matching logarithmic guarantee, or the characterization of functions in Talagrand's selection problem.

## Reproduction

The [toolchain](lean-toolchain) fixes Lean 4.33.1. The [Lake file](lakefile.toml) pins Mathlib to `0df444a360eaa60ab8c11dca51a86af692955474`. The [manifest](lake-manifest.json) records the transitive dependencies.

With Elan, Git and GNU Coreutils installed, run these commands from this directory. A fresh installation needs network access for the toolchain and dependencies.

```sh
sha256sum -c SHA256SUMS
lake exe cache get
lake build Elton
lake env lean Audit.lean
```

[Audit.lean](Audit.lean) prints the definition of `Selection`, the three principal theorem signatures and the axiom dependencies of all 16 public theorems. The expected dependency list is `propext`, `Classical.choice` and `Quot.sound`.

## Verification record

A clean source-by-source build compiled all nine Lean files without warnings. A separate Linux project directory was then used to run `lake build Elton` and `lake env lean Audit.lean`. All 12 input files passed the checksum check before and after this build. It also completed without warnings. The two audit outputs agreed on the definition of `Selection`, all three principal theorem signatures and all 16 axiom reports. Every report listed only `propext`, `Classical.choice` and `Quot.sound`.

Both runs used precompiled dependencies. The second run checked all nine dependency revisions against the manifest. A fresh network download of the dependency cache was not tested.
