# The logarithmic loss in a two-parameter Gaussian Elton inequality

Siyuan Li

The [paper](main.pdf) ([LaTeX source](main.tex)) gives a sharp quantitative negative answer to [Naor's Question 104](https://arxiv.org/pdf/2112.11523v5#page=53). Given $n$ unit vectors with expected Gaussian sum norm at least $\delta n$, the question asks for a subset of at least $sn$ vectors with lower $\ell_1$ constant $t$ and $t\sqrt s\ge c\delta$. We read the undefined upper index $m$ as $n$, in line with [the surrounding formulas](https://arxiv.org/pdf/2112.11523v5#page=52).

## Quantitative result

For $n=4^L$ use the $n$ root-to-leaf paths of a complete four-ary tree as weighted unit vectors in $\ell_1$. Every internal level contributes the same amount to the Gaussian expectation. A pair of leaves sharing a long prefix bounds the lower constant on any selected set. In this example

$$
\mathbb E\bigg\|\sum_{i=1}^n g_i x_i\bigg\|_1
=\sqrt{2/\pi}\,(1+L/2)\sqrt n,
\qquad \max t\sqrt s = 1/\sqrt n .
$$

The maximum is over triples satisfying the size and lower norm conditions. The paper computes the optimal lower constant at each subset size and gives a random-sign counterexample. Combining the example with [Rudelson and Vershynin, Theorem 6.5](https://annals.math.princeton.edu/wp-content/uploads/annals-v164-n2-p06.pdf#page=35) shows that the sharp general guarantee for unit vectors has order $\delta/\log(2/\delta)$ as $\delta\to0$.

The qualitative failure also follows from [Talagrand's 2004 example](https://doi.org/10.1007/BF02803497) separating infratype two from type two. Section 1 spells out the implication. Section 5 characterizes the positive functions in the selection problem posed after [Talagrand's 1992 Corollary 1.2](https://doi.org/10.1007/BF01231880), for vectors of norm at most one. For nonincreasing functions the criterion is $\int_1^\infty \xi(u)\,du/\sqrt u<\infty$.

## Formal scope

The [Lean project](lean/README.md) proves the negative answer to the Gaussian question by the explicit tree construction. The main declarations are in [Elton/Main.lean](lean/Elton/Main.lean).

- `Elton.gaussian_path_norm` computes the expected norm in terms of the absolute first moment of a standard normal.
- `Elton.counterexample` constructs data violating the conclusion for each proposed positive constant, including a probability space with the required independent Gaussian family.
- `Elton.no_universal_constant` negates the uniform statement.

Lean needs only positivity of the absolute first moment and the upper bound on every admissible selection. The closed form of that moment, attainment at each subset size, the random-sign variant, the implication from infratype, the matching general bound and the classification of functions are proved on paper only.

## Reproduction

Verify the checksums before recompiling. PDF metadata can change across builds. Use pdfLaTeX with `geometry`, `amsmath`, `amssymb`, `amsthm` and `hyperref`. The paper uses `microtype` when available.

~~~sh
sha256sum -c SHA256SUMS
pdflatex -halt-on-error main.tex
pdflatex -halt-on-error main.tex
pdflatex -halt-on-error main.tex
~~~

The project pins Lean 4.33.1 and [a Mathlib revision](lean/lakefile.toml). With Elan, Git and network access for dependencies and caches, run

~~~sh
cd lean
sha256sum -c SHA256SUMS
lake exe cache get
lake build Elton
lake env lean Audit.lean
~~~

[Audit.lean](lean/Audit.lean) prints the selection condition, the main statements and axiom reports. The only expected axioms are `propext`, `Classical.choice` and `Quot.sound`.

## Disclosure

Siyuan Li set the research goals and acceptance criteria. OpenAI Codex with GPT models developed the proofs, drafted the manuscript, wrote the Lean code and performed internal AI reviews. No independent human peer review is claimed.
