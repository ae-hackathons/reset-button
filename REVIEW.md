# Scope and prior work

Literature check on 20 December 2026

* [The Černý reset threshold constant, entry 106](https://teorth.github.io/optimizationproblems/constants/106a.html) records the cubic coefficient strictly below 1/8 and cites the December 2026 result by Gu. [The progress log](https://teorth.github.io/optimizationproblems/progress.html) supplies dates and context. Its entry carries a verification flag.
* [Gu’s paper, Theorem 1.2](https://github.com/FireflySentinel/wp-open-math-problem-llm-experiment/blob/8de96b397df3a1233734d6718872470f262b1a76/cerny-conjecture/paper/cerny-below-one-eighth.pdf) gives a strict inequality. [The corresponding theorem in Lean](https://github.com/FireflySentinel/wp-open-math-problem-llm-experiment/blob/09e46014c5e1c9388ea591b0a5da7dc595f62f40/cerny-conjecture/lean/Cerny/Main18.lean) quantifies existentially over the saving. It would be incorrect to claim credit here for breaking 1/8.
* [Shitov’s earlier paper](https://arxiv.org/abs/1901.06542) and [the history of the conjecture](https://mathworld.wolfram.com/CernyConjecture.html) provide background. Earlier cubic constants above 1/8 are superseded for this particular comparison by Gu’s strict inequality.

The target here is a quantitative refinement of an open optimization problem. We found no explicit numerical gap below 1/8 for arbitrary synchronizing machines in the sources checked. Searches covered Černý, reset thresholds, cubic constants, 1/8, explicit bounds and Gu. Indexes can lag recent work. We do not claim first priority, an independent discovery of Gu’s theorem or a solution of the quadratic conjecture. We have no evidence that the guaranteed gap exceeds the optimal one extractable from prior arguments.

## What changes

We supply a specific positive saving and verify it without assuming Gu’s final theorem as a hypothesis. The proof reuses substantial earlier machinery. It keeps the actual count of slow pairs crossing a cut, separates short images into two classes when the cut is small, and obtains a finite disjunction at three fixed size thresholds. An interval of savings survives both limiting endpoint cases. The estimate of the coefficient is explicit even though the starting size is existential. See [the source map](CHECKING.md) and [provenance](UPSTREAM.md).

The resulting inequality is a genuine theorem for arbitrary alphabets with an extremely small improvement in stated precision. It does not lower the exponent. There is no practical performance claim. The scientific value is in the quantitative proof and the finite compression estimates. Novelty and significance warrant external assessment.
