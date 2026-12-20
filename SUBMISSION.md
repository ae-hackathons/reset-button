# The Reset Button: An Explicit Bound for Černý’s Problem

How many button presses can reset a machine when you cannot see its starting state? Černý asked in 1964 whether (n − 1)² always suffice for a resettable machine with n states.

We proved that for all sufficiently large n, every such machine has a reset sequence of length at most (1/8 − 10⁻⁷⁴⁰⁰⁰) × n³. Qiyuan (Alex) Gu had already proved a fixed saving below 1/8. We give a specific amount that works.

The key step counts pairs of states that take a long time to merge. We show that in the difficult cases at least one of three ranges of set sizes must shrink faster than the previous estimate. We used AI to develop the proof. Lean 4 verifies the complete argument, building on Gu’s formalization.

This is a theoretical refinement. The saving is tiny and the quadratic conjecture remains open. The demo separately finds shortest resets for Černý’s classic machines.

## Project links

- [Live demo](https://ae-hackathons.github.io/reset-button/)
- [GitHub](https://github.com/ae-hackathons/reset-button)
- [Paper](https://ae-hackathons.github.io/reset-button/paper.pdf)
- [Public slides](https://ae-hackathons.github.io/reset-button/talk.pdf)
- [PowerPoint](https://ae-hackathons.github.io/reset-button/talk.pptx)
- [Slides for ae.studio](https://docs.google.com/presentation/d/12-hbO_9MnPkCUktj6dW1t5ZYsr0XPgbiQlTL3i694d4/edit?usp=drivesdk)
- [Lean proof](https://ae-hackathons.github.io/reset-button/lean-proof.zip)
- [Verification](https://ae-hackathons.github.io/reset-button/verification.txt)
- [Research context](https://teorth.github.io/optimizationproblems/constants/106a.html)
- [Cover](https://ae-hackathons.github.io/reset-button/cover.png)
- [Literature and scope](REVIEW.md)
