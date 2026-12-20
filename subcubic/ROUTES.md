# What a slow machine would have to do

The general limit remains unproved. The new results constrain the same pair across many different set sizes. They also isolate one way in which an attempted contradiction fails.

Here n is the state count. A word acts on all states at once. An image is the set of possible states after a word, and its rank is the number of states in that image. The merging time of two states is the length of the shortest word sending both to the same state.

## 1. Many ranks must resist even a batch of mergers

Fix an integer k ≥ 1. Call a reset cheap if its length is at most n³/k. Put T = floor(n²/(2k)). Consider the following property of a reachable set S of size at least two.

> Whenever a word loses j ≥ 1 members of S, its length exceeds jT.

[Theorem many_ranks](Faster/Toll.lean) proves that if there is no cheap reset, **more than n/k different ranks** have at least one reachable set with this property. They need not lie on one trajectory. No connectivity assumption is required.

To see this, start at the full set. If a batch costing at most T per lost state exists, take it. Otherwise merge one pair using at most n²/2 presses by the pair graph bound. The latter case can occur at most once per resistant rank, since each step strictly lowers the rank. If there are m such ranks, this gives a reset in at most nT + mn²/2 presses. Now m ≤ n/k would suffice for a cheap reset. Lean formalizes the argument by recursion on the current rank in charge.

## 2. One exact time, one pair, many ranks

Assume the unrestricted subcubic limit fails. The [previous reduction](PROOF.md) gives a sequence of strongly connected slow machines, fixed k ≥ 1 and i ≥ 8k, and s = floor(n²/(2i)). Write L = floor(n²/(64i²)).

[Theorem global_lock](Faster/Robust.lean) proves that for every integer h ≥ 64i², infinitely many members admit all the following choices.

1. Choose v of length at most n²/h. Fewer than s/h exact times from 1 through s appear inside Qv.
2. Choose d between floor(s/2)+1 and s absent from Qv. At most 16i ordered pairs in the whole machine have merging time d.
3. Choose a **single ordered pair e** of time d and a prefix p of length at most s.
4. Now let an adversary choose **any** word u of length at most L.

After this choice, more than n/(16ik) distinct ranks r still have the following property. There is a reachable resistant set S of size r as in Section 1. Starting at S, read p, then u, then v. Some further word z reaches a set Y of the same size r containing e. No pair in Y merges in fewer than d presses. The length of puvz plus d is at most 2n². The cost of initially reaching S is excluded.

The order of choices matters. The pair, its exact time and the prefix are fixed before u. The ranks, S and z may depend on u. Different ranks can need different z. Immediately after v the pair cannot yet be present, since the current set is contained in Qv. The cost of the entire trip including the final merger must exceed T by resistance.

### Why a fixed pair exists

* [Gate.lean](Faster/Gate.lean) counts exact times. Different times require disjoint sets of ordered pairs. Even after discarding the times already present in Qv, at least s/4 candidate times remain in the upper half. There are only n² ordered pairs. This gives the bound 16i including the rounding of s.
* After any preliminary word w with |w| + d ≤ T, each resistant set still has its starting size and cannot shrink within the next d steps. Follow a shortest compression and stop d steps before the end. The set there contains a pair of time d. An easier pair would shorten the compression.
* For each candidate pair, count the ranks from which a route remains possible after w, including the cost of w in the 2n² budget. [Game.lean](Faster/Game.lean) proves these counts can only fall as w grows. Every route from a longer prefix is also a route from the shorter one.
* At any allowed prefix at least one pair still serves more than n/(16ik) ranks, by counting the ranks from Section 1. Suppose each such pair could always be pushed below or down to that threshold in another 2L presses. Process the at most 16i candidates in turn. A pair already eliminated stays eliminated. The total cost is at most 32iL ≤ s, and 2s ≤ T. This would eliminate every pair while some pair must still qualify. Hence one pair survives every extension of length at most 2L from some prefix p. In particular it survives uv.

## 3. A different sufficient condition

Call a pair covered by w if w merges its two states. A list of words is tested with each word starting afresh from the original states.

[Theorem bundle_bound](Faster/Batch.lean) uses b = 2k²((8k)² + 1). For any synchronizing machine with n ≥ 2k, if at most n²/b words of length at most n² cover all but at most n²/b ordered pairs of distinct states, the machine has a reset of length at most n³/k. Connectivity is unnecessary for this finite statement.

This proves the subcubic limit for sequences with lists of size o(n²) and o(n²) exceptions. The sequence wrapper uses the strongly connected AutSeq type. There is no need to concatenate the listed words.

Indeed, a slow machine has a resistant S with r = |S| > n/k. A word of length at most n² loses at most 4k members of S. If it loses j, at most 2j states belong to nonsingleton fibers, since a fiber of size t ≥ 2 costs t − 1 losses. Consequently each word covers at most (8k)² ordered pairs of S, by [few_kills](Faster/Packing.lean). The proposed list and exceptions together could cover at most n²/(2k²) pairs, less than r(r−1).

We have no proof that these lists always exist. Assigning one shortest word per pair generally yields only a quadratic upper bound on list size. The little-o improvement is essential.

## 4. Why sharing a target does not force a shared route

The tempting inference is that if many sets can each reach the same pair without shrinking, one continuation can do this for several of them. [Theorem no_common_route](Faster/Separate.lean) disproves the two-set version of this inference, even for nested reachable sets in a strongly connected synchronizing machine.

| Starting state | a | b |
| --- | --- | --- |
| 0 | 3 | 2 |
| 1 | 2 | 3 |
| 2 | 1 | 1 |
| 3 | 4 | 4 |
| 4 | 3 | 0 |

The letter b cycles through all five states. The word abaababa resets them. The words ababa and abbbb reach X = {2,3} and Y = {0,1,2,3}, respectively. Both sets satisfy the resistance condition at T = 2.

* From X, the word abab reaches {0,4} without loss.
* From Y, the word ab reaches {0,1,3,4} without loss.
* In either image, a merges 0 and 4 in one step.

No word can put both 0 and 4 in the image of X while preserving the size of Y. Lean checks an invariant with ten pairs of sets. Initially the pair is (X,Y). Each letter stays in this list or reduces the size of the second set permanently. In every listed configuration the first set lacks at least one of 0 and 4. Induction covers input words of every length. The separate finite check for resistance only needs lengths up to twice the initial size, since longer words already pay more than twice the maximum possible loss.

[route_search.py](route_search.py) is the seeded discovery search. Run it with Python 3.10 or newer. The Lean proof uses the transition table directly and is independent of Python.

**Scope.** This example has a one-step target and two ranks. It does not realize the asymptotic obstruction with a quadratic target time and linearly many ranks. It eliminates a shortcut, leaving the central question open. In particular we have not proved that a positive fraction of all pairs can always be merged in batches large enough for Section 3.
