# How could a cubic reset time survive?

A deterministic machine starts in an unknown state. Each button maps every state to a new state. A reset word is one sequence of buttons that sends all starting states to the same state. We consider machines for which such a word exists. Write R(n) for the largest minimum reset length among n-state machines.

**The general target R(n) = o(n³) is unresolved here.** This follow-up proves three sufficient conditions for subcubic reset times and a necessary condition for failure of the general target. It gives no fixed exponent improvement such as O(n^2.99). No research priority is claimed.

[Proof walkthrough](PROOF.md) · [Examples and limitations](EXAMPLES.md) · [Checked statements](verification.txt) · [Lean entry point](Faster.lean)

## What the proofs say

Consider a sequence of strongly connected synchronizing machines with n tending to infinity. Strong connectivity means we can drive any one state to any other state. For a set X of possible states, write Xw for the possible states after word w. Q is the entire state set.

Any one of the hypotheses below suffices for the shortest reset length divided by n³ to tend to zero. The constants in each hypothesis must work as n grows. They may depend on the indicated tolerance or scale.

1. **A bounded cover by images of nearly minimum size.** Fix p ≥ 1. For each integer h ≥ 1, there is a fixed g ≥ h such that, eventually, with d = floor(n²/g), some prefix of length at most d has all its future images contained individually in one of p sets. Each set is itself an image Qu reached within d steps, of size at most n/h above the smallest rank possible within 2d steps. See [subcubic](Faster/Limit.lean) and its single-letter specialization. The p sets may vary with the machine.
2. **Frequent joint appearance of pairs.** For every i ≥ k ≥ 1 there are fixed positive integers c,H. Eventually, for every R = Qv with |v| ≤ n²/H and |R| ≥ n/k, we can sample from a finite list of words u of length at most s = floor(n²/(2i)). Each distinct ordered pair that can ever occur together in some Rz has probability at least 1/c of occurring in Ru, with at most s exceptional ordered pairs. Repetitions are allowed. The length of the list is unrestricted. See [spread_subcubic](Faster/Fraction.lean).

3. **Merging pairs with a short list of inputs.** There are o(n²) words, each of length at most n², that between them merge all but o(n²) ordered pairs. The [finite estimate](Faster/Batch.lean) for this condition also applies without strong connectivity.

## Exact merging times and repeated losses

The [new argument](ROUTES.md) shows that a hypothetical slow family must have linearly many different reachable set sizes where removing j states costs more than a fixed multiple of jn². One particular pair must remain attainable across linearly many sizes even after an adversary chooses a short input. The word that reaches the pair may depend on the size. See [global_lock](Faster/Robust.lean).

## What failure of the general bound would force

[global_obstruction](Faster/Universal.lean) and [global_escape](Faster/Levels.lean) start from the negation of the global target, including machines without strong connectivity. They produce strongly connected machines of growing size and **fixed** integers k ≥ 1 and i ≥ 8k with reset times greater than n³/k. Put s = floor(n²/(2i)). For every integer h ≥ 1, infinitely many members of the sequence have the following behavior.

* A word v of length at most n²/h leaves a set R of at least n/(8k) possible states. In every X = Ru for |u| ≤ s, each state can be merged within s steps with fewer than n/h other members of X.
* One can also require that fewer than s/h different minimum pair-merging times between 1 and s appear inside each X. Yet for every such X and every d from 1 through s, some later image Xz still has at least n/(8k) states and contains a pair taking exactly d steps to merge.

The second conclusion uses the first at a tighter tolerance 4ih, so the same prefix can witness both. The word z may depend on u and d. It has no length guarantee. In particular, these quantifiers do not imply that one image realizes all the times. The [subsequent argument](ROUTES.md) extracts a common pair and studies whether the routes to it can be combined.

## Reproduce

With Elan and the pinned Lean toolchain available, run the following commands in this directory. The first build needs access to mathlib and its dependencies. The optional Python tests use only the standard library (Python 3.10 or newer).

~~~sh
lake exe cache get
./verify.sh
python3 tests.py | diff - smoke.txt
~~~

The verification script builds the library, checks eighteen declarations against the standard three-axiom list, and scans the project sources for proof placeholders and selected shortcuts. The log is an excerpt with the version, build completion and direct Lean output. The finite experiments are separate from every formal proof.

## Context and attribution

The [optimization problems record](https://teorth.github.io/optimizationproblems/constants/106a.html) and [Gu's result](https://doi.org/10.5281/zenodo.25196201) concern the leading cubic constant. Our earlier [Reset Button project](https://github.com/ae-hackathons/reset-button) gave a particular positive saving below 1/8. No fixed positive coefficient of n³, however small, suffices for this target.

This package builds on Qiyuan (Alex) Gu's [paper](https://github.com/FireflySentinel/wp-open-math-problem-llm-experiment/blob/8de96b397df3a1233734d6718872470f262b1a76/cerny-conjecture/paper/cerny-below-one-eighth.pdf) and [Lean library at 09e46014](https://github.com/FireflySentinel/wp-open-math-problem-llm-experiment/tree/09e46014c5e1c9388ea591b0a5da7dc595f62f40/cerny-conjecture/lean). The upstream Cerny directory and Cerny.lean are included unchanged under Apache 2.0. The Lake configuration builds the Faster extension in place of the original submission wrapper. Relative.lean adapts the arguments in Sec21 and Sec21Asymp to reachable images. Universal.lean adapts the supremum and component transfer in Main18. The extension is distributed under the accompanying [license](LICENSE). No endorsement by the upstream author is implied.
