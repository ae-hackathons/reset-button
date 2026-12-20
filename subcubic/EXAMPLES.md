# Testing the assumptions

These are hand arguments and finite Python checks. The Lean results do not use them.

## Three machines with the same reset time

Use m ≥ 3 sites numbered 0 through m−1. Each site has two possible tags, giving n = 2m states. A letter chooses an action on the sites and an allowed pattern of tags. The site action is the identity, an adjacent swap, or the map sending 1 to 0 and fixing the other sites. The letter ignores the old tag and applies the pattern at the destination site.

* Global patterns are constant, either all zeros or all ones.
* Free patterns are arbitrary.
* Rare patterns have at most two ones.

All three systems are strongly connected by adjacent swaps and a final choice of tag. After one or more letters, each occupied site has one tag. The sum of the occupied site indices falls by at most one per step. The first loss of the kth site must end in a merger, leaving 0 occupied. Thus the k missing indices are positive and their sum is at least k(k+1)/2. This bound is attained by moving site j left through the empty sites to 1 and merging into 0, for j = 1 through k. The shortest reset time is exactly m(m−1)/2. Already a single input eliminates at least half the states, so an assumption of uniformly negligible initial rank loss would fail.

### Global patterns satisfy the letter condition

Take the two identity actions with constant patterns. Their images cover every single-letter image. In 2d steps the number of lost sites is at most 2√d. For any h one can take g = 4h² and d = floor(n²/g), giving loss at most n/h. This proves the condition in letter_subcubic.

### Free patterns separate the two sufficient conditions

No fixed p works for the bounded cover. Take h = 100. At any g ≥ h the seed can have lost at most √(2d) sites, leaving a linear number r. An empty covering word is impossible for large m since the rank gap from the full set is at least m. Every nonempty covering word gives at most one tag per site. The identity retaggings of the seed give 2^r incompatible patterns on those r sites, each requiring a different covering set.

PairSpread does hold. For i ≥ k ≥ 1 take H = (64i)². Any prefix of length at most n²/H leaves all but at most n√(2/H) sites occupied. Exclude ordered pairs touching those missing sites and distinct pairs at one site. Their count is at most 4n²√(2/H) + n, below floor(n²/(2i)) for sufficiently large n. Uniform identity retagging covers every remaining distinct pair with probability 1/4.

### Rare patterns defeat both hypotheses

The same cover argument applies with at least r different patterns. For PairSpread take k = 2 and i = 64. Use the all-zero identity letter as the prefix, permitted eventually for any fixed H. All m(m−1) ordered pairs of distinct sites tagged one can co-occur. Every continuation contains at most two such ordered pairs. Even after removing floor(m²/32) exceptions, a fixed lower probability 1/c would force the expected number present to grow without bound. This contradicts the upper bound of two.

This last family rules out deriving either hypothesis solely from synchronization and strong connectivity. It resets quadratically. It gives no evidence of a cubic lower bound. In fact every pair merges in at most 2m steps by moving the left site to 0 and then the other to 1 and merging. It cannot exhibit the full interval of exact times in global_escape for fixed i and large m.

## Finite checks

[tests.py](tests.py) performs breadth-first search on subsets in all three variants for 3 ≤ m ≤ 6. It also enumerates all unordered pairs of distinct maps on four labelled states, selecting the 9,324 strongly connected synchronizing machines by reachability of all singletons from Q. This criterion works because a word sending Q to a specified singleton sends every starting state there.

The run considered 62,964 reachable images of size at least two, checked the degree inequality under continuations 1,058,400 times, and found maximum reset time 9. The chain check counts quick pairs over a union of reachable images. See [smoke.txt](smoke.txt) for the transcript. These checks cannot establish an asymptotic statement.
