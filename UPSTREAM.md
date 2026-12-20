# Source and credit

This repository builds on Qiyuan (Alex) Gu’s [paper](https://github.com/FireflySentinel/wp-open-math-problem-llm-experiment/blob/8de96b397df3a1233734d6718872470f262b1a76/cerny-conjecture/paper/cerny-below-one-eighth.pdf) and [Lean formalization at 09e46014](https://github.com/FireflySentinel/wp-open-math-problem-llm-experiment/tree/09e46014c5e1c9388ea591b0a5da7dc595f62f40/cerny-conjecture/lean). The Apache 2.0 license is included in LICENSE.

* Cerny.lean and Cerny/ reproduce the upstream mathematical library unchanged. The toolchain and dependency lock come from that revision. The build configuration replaces the upstream Solution wrapper with the Faster target. The upstream paper is linked separately.
* Faster/Outer.lean, Faster/Main.lean and Faster/Explicit.lean adapt parts of Gu’s Final18 and Main18. The changes include explicit margins, a fixed initial budget, the endpoint argument, the transfer of the gap and the stated coefficient. Faster/Cut.lean expands the degree count underlying Gu’s Section6 argument. Faster/Edge.lean also uses portions of the sequence and summation arguments in Final18 and Main18.
* The extension is in Faster/ and Faster.lean. It relies on Gu’s finite growth, degree, closure, rank, asymptotic and component lemmas. The connected dependency graph is compiled locally. Gu’s final strict inequality alone does not supply a number.
* The demo implements the classical Černý family, up to relabelling. It is independent of the Lean proof.

Prepared by Tiago de Gaspari with AI assistance. The extension and demo are distributed under the accompanying Apache 2.0 license. The extension is independent work and does not imply endorsement by upstream authors.
