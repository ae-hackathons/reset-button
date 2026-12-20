# The Reset Button

> **Indago verification**
>
> The stable Lean 4.35.0 build passed. Indago’s local checker reported 294 theorems and no rejections, but printed internal errors. Hosted verification remains pending.
>
> [Verification details](INDAGO.md) · [Stable build package](indago-stable.zip)

One sequence must take every starting state to the same destination. For a machine with n states, how many presses might we need?

[Try the demo](https://ae-hackathons.github.io/reset-button/) · [Read the paper](paper.pdf) · [Public slides](talk.pdf) · [PowerPoint](talk.pptx) · [Lean proof](lean-proof.zip)

## The theorem

For every sufficiently large n, every synchronizing complete deterministic automaton on n states has a reset word of length at most

$$
\left(\frac{1}{8}-10^{-74000}\right)n^3.
$$

This is a quantitative refinement of [Qiyuan (Alex) Gu’s strict inequality](https://doi.org/10.5281/zenodo.25196201) on [constant 106](https://teorth.github.io/optimizationproblems/constants/106a.html). Gu proved a positive gap exists. This project verifies a specific gap. The coefficient is explicit and the size threshold is existential. The saving is minuscule. The Černý conjecture that (n − 1)² always suffices remains open.

See [the two formal statements](Faster/Decimal.lean), [verification log](verification.txt), [prior work and limitations](REVIEW.md) and [upstream attribution](UPSTREAM.md). Independent review of novelty is welcome.

## Can we beat cubic growth?

The [follow-up](subcubic/README.md) proves that reset time divided by n³ tends to zero for three classes of strongly connected machines. The conditions concern coverage of future images, joint appearance of pairs, and how many input sequences suffice to merge almost all pairs between them.

A [new obstruction theorem](subcubic/ROUTES.md) shows that in a hypothetical slow family one fixed pair would have to remain attainable across linearly many set sizes even after an adversary chooses a short input. A [five-state counterexample](subcubic/Faster/Separate.lean) shows why two routes to the same pair cannot always be combined. **The unrestricted case remains open in this work.**

[Proof walkthrough](subcubic/PROOF.md) · [Limits and examples](subcubic/EXAMPLES.md) · [Lean 4.35.0 package](subcubic.zip) · [Verification log](subcubic/verification.txt)

The follow-up is a separate Lean project. Run its verification script from the subcubic directory. The paper and slides cover the original coefficient bound.

## How the proof works

Suppose there were arbitrarily large machines beating our bound. Track the fewest presses needed to rule out each successive number of states. The differences between consecutive costs add up to the shortest reset length. We show the earlier estimate has slack over a whole range of these differences.

* Gu’s estimates give a numerical margin directly except near two values of a limiting fraction of states removed.
* In those remaining cases we prove that at least one of [three guarantees](Faster/Windows.lean) applies. For every set in the successful size range there is an input that shrinks it within the specified number of presses.
* The key case is a reachable set of about half the states. A bound on the number of slow pairs crossing its boundary forces each short continuation to lie almost entirely on one side. [Two groups suffice](Faster/HalfCut.lean) for Gu’s rank count. The resulting upper bound contradicts the number of pairs required by a long delay.
* [Summing the savings](Faster/Save.lean) excludes the remaining counterexamples. [The final reduction](Faster/Main.lean) covers machines with any alphabet, including those where some states cannot reach others.

## Reproduce it

Run `lake exe cache get` followed by `bash verify.sh` with elan installed. See [checking instructions](CHECKING.md) for the source map. The proof archive includes the upstream Lean modules and the full extension. The [public PDF](talk.pdf) contains this archive as an attachment. The [speaker guide](TALK.md) accompanies the deck.

Open index.html locally or [use the live site](https://ae-hackathons.github.io/reset-button/). Run `node test.cjs` to check the demo. Its breadth-first search explores the classical Černý family from 2 to 12 states. The formal proof is independent of this calculation.

[Hackathon materials](SUBMISSION.md) · [LaTeX source](paper.tex) · [ae.studio slides](https://docs.google.com/presentation/d/12-hbO_9MnPkCUktj6dW1t5ZYsr0XPgbiQlTL3i694d4/edit?usp=drivesdk)

Tiago de Gaspari · AI-assisted research · December 2026
