# The proof and its stopping point

## 1. Find a large set that is difficult to shrink

Write T(j) = floor(n²/j) and let D(t) be the largest defect n − |Qw| over words of length at most t. A set is hard through time t if all words of length at most t preserve its size. Call a reset cheap at k if k times its length is at most n³.

If every set of size at least n/(8k) can be shrunk in 2T(8k) steps, repeat until at most floor(n/(8k)) states remain. Shrink these using at most n² steps per loss, by following a shortest path merging a pair. The total is within the cheap budget. Thus a machine with no cheap reset has a hard set A of size at least n/(8k). See [cheap](Faster/Obstruction.lean).

## 2. Count inside a reachable image

Work for now with |A| ≥ n/K. Inside a reachable image R = Qv join two distinct vertices if some word of length at most t merges them. Let M(t) be the maximum degree in R. For S ⊆ R hard through V, write W(t) for the vertices of R having a neighbor in S at time t.

Suppose B ≥ l + n + |v| and e ≥ D(|v| + B) − (n − |R|). After any word of length at most l we can drive a chosen state to any z in R within B total steps. Use strong connectivity to get to a preimage of z and finish with v. This maps R inside itself and misses at most e members of R by the definition of D.

Choose z of degree M(t), with t+B ≤ V. Pulling its neighbors back through that word gives at least M(t) − e distinct neighbors of the chosen state by t+B. For y in W(l) we can begin by merging y with a specified x in S. In this case every neighbor pulled back must lie outside S, since a preimage in S would give a collision inside S by time V.

Count ordered incidences from S into R in both directions. Each x in S contributes at least M(t) − e. Each old y in W(l) has at most M(t+B) + e − M(t) neighbors in S, while each new vertex contributes at most M(t+B). Thus [count](Faster/Relative.lean) gives

~~~
|S| M(t) ≤ |S| e + |R| (M(t+B) + e − M(t))
             + M(t+B) |W(V) ∖ W(l)|.
~~~

The point of working inside R is that e counts only the additional rank loss. The first few letters may already have removed a positive fraction of all states.

## 3. Iterate without choosing a scale after seeing the machine

Suppose |S| ≥ n/K and M(U) ≥ n/g. Set N = 16Kg. Assume Ne ≤ n and U + NB ≤ V. Since M never exceeds n, one of the N successive increments of width B starting at U is at most n/N. Substituting in the incidence inequality gives

~~~
|W(V) ∖ W(l)| ≥ n/(2K).
~~~

See [grow](Faster/GrowthStep.lean). To iterate, both the degree and the new rank loss must be controlled at compatible scales. Here is the choice in [plan](Faster/Plan.lean).

Fix any positive integer schedule g(i). For depth d and j ≥ 1, choose b ≥ j independently of the machine. For n ≥ b and A hard through 2T(j), the induction produces one of two outcomes.

* For some i between j and b, an image Qv has size at least n/K, |v| ≤ T(g(i)), and M(T(i)) < n/g(i) there.
* For one word v of length at most T(j) with defect at least D(T(b)), the sets R = Qv and S = Av have |W(T(j))| ≥ dn/(2K).

Depth zero uses a word attaining D(T(j)). For the step take N = 16K g(2j), start at a₀ = 2jN + g(2j), and let aᵣ₊₁ be the depth-d output denominator for input 4aᵣ + 1. Take b = a_N. The decreases of D(T(aᵣ)) telescope to at most n. Choose consecutive a,a′ with decrease at most n/N.

Use the child at 4a + 1. Its first outcome already suffices. Otherwise keep its very same word v. Set l = T(4a), B = 3l, U = T(2j), and V = T(j). Now l ≥ n, |v| ≤ l, |v| + B ≤ T(a), and U + NB ≤ V. The child's guaranteed defect at least D(T(a′)) makes e ≤ n/N available. Either the degree is small at U or growth adds n/(2K) vertices beyond the child's count. Hardness survives because |v| + V ≤ 2T(j).

Depth 2K+1 would put more than n vertices in W, so only the first outcome survives. With K = 8k this gives [reset_or_sparse](Faster/Obstruction.lean).

## 4. Fix one time scale for arbitrarily small errors

If a sequence violates the cheap bound infinitely often, some fixed i ≥ 8k must allow the first outcome with arbitrarily large tolerances h in place of g(i), infinitely often among those violations. Otherwise choose for each i a tolerance g(i) that eventually fails there. Only finitely many i up to the resulting b have to fail at once, contradicting the finite theorem.

Set s = T(2i). For any word u of length at most s, each neighbor in Ru at time s pulls back to a distinct neighbor in R at time T(i), since 2s ≤ T(i). The sparse degree bound therefore holds simultaneously in every Ru. See [fixed_scale](Faster/Barrier.lean).

The global step uses Gu's component reduction. If every k eventually works uniformly for strongly connected machines, a general machine has a reset of length at most n³/k + n² + N³, where N is the threshold at k. Taking k large and then n large proves the global limit. Contraposition yields [global_obstruction](Faster/Universal.lean).

## 5. Two ways to reach a contradiction

A shortest compressing word for a hard set marks a pair that merges at its end. With d steps remaining, the pair then present needs exactly d steps to merge, since an earlier merger would shorten the word. Thus the last s steps supply 2s distinct ordered pairs in the union of the visited images. This is Gu's [compression chain](Cerny/Chain.lean).

**Bounded cover.** Apply the cover seed to the hard set. Each visited image now lies in one of p sets X = Qu. For h = 16pi and the associated g ≥ h, arrange a sparse prefix v of length at most T(g), using the finite schedule. The subset Qvu misses at most n/h points of X, by the rank hypothesis at 2T(g). It contains at most n²/h ordered quick pairs by degree pullback. Pairs incident to missing points add at most 2n²/h. Thus 2s ≤ 3pn²/h, impossible for n ≥ 2i. See [cover_count](Faster/Covering.lean) and [finite_bound](Faster/Subcubic.lean).

**Pair probabilities.** Start the chain from Av inside the sparse R. Take h ≥ max(H,4ic). After the s exceptions at least s ordered pairs remain. Their expected count in a sampled Ru is at least s/c. But every such image has fewer than n²/h quick pairs. For n ≥ 2i we have n² < 4is, a contradiction. See [fractional_count and spread_subcubic](Faster/Fraction.lean).

## 6. The precise gap

For any short u, each distinct minimum time in [1,s] inside X = Qvu requires a different ordered quick pair. At tolerance 4ih the count is therefore less than s/h. Meanwhile Avu is still hard through s and of its original size. Following a shortest compression from Avu realizes every d in [1,s] in some later Xz of at least that size. See [global_escape](Faster/Levels.lean).

A general argument would need to rule out this behavior on slow machines, or bypass it. A promising sufficient statement would force one short continuation to realize a positive fraction of the times that are individually accessible later at large rank. Each later word can depend on the time. Counting the union gives no such single continuation. [The rare-pattern example](EXAMPLES.md) rules out the simpler idea of proving frequent joint appearance for all co-occurring pairs from connectivity alone.

[Continue to the shared-pair argument, a third sufficient condition and the remaining gap.](ROUTES.md)
