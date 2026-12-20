# The Reset Button

Allow five minutes. Open [the demo](https://ae-hackathons.github.io/reset-button/) with four states. The PDF contains the proof archive. The extension modules are in the PowerPoint speaker notes.

## 1. The Reset Button

Can one sequence of button presses reset a machine from every starting state?

Tiago de Gaspari    /    AI Math Hackathon

The machine has a hidden state. Each button follows a fixed rule. We want to stop worrying about how it was left. Try the demo at https://ae-hackathons.github.io/reset-button/

## 2. You cannot see the starting state

The machine could be at any of four numbers.

Press A to move clockwise. Press B to move 3 to 0 and leave the other numbers alone.

You must use the same buttons for every possible start.

The filled circles show every place the machine might be. They describe our uncertainty about one machine. Every button acts on all possibilities at once.

Interactive demo    /    Four states

## 3. One press removes a possibility

Press B. Starts 0 and 3 now both lead to 0.

Those two starts now behave identically. Three possibilities remain.

Pressing B again does nothing. We need A to move the states around.

We call this merging. Once two possible histories agree, no later button can separate them. The pause between merges can be long.

Interactive demo    /    After B

## 4. Nine presses bring every start to 0

B A A A B A A A B

The three A presses bring two possible states to 3 and 0. The next B merges them. Do this twice.

The demo checks every shorter length. Nine is the minimum here.

The search explores sets of states in order of distance. After the first B we have 0, 1, 2. After BAAAB only 0 and 1 remain. Three more rotations and B finish the reset.

Interactive demo    /    A shortest reset

## 5. How long could a reset take?

Černý asked in 1964 whether (n − 1)² presses always suffice for n states.

The question covers every machine that can be reset, with any number of buttons. The family in the demo needs exactly that many presses.

The conjecture remains open. A general guarantee still grows like n³.

For four states the prediction is three squared, or nine. We study the largest possible shortest reset length. A universal guarantee must also cover rules radically different from our two buttons.

J. Černý (1964)    /    Optimization problems, constant 106

## 6. We put a number on the saving

For large enough n, every resettable machine can reset in at most (⅛ − 10⁻⁷⁴⁰⁰⁰) × n³ presses.

Gu proved that some fixed amount can be taken off ⅛. We proved that one specific amount works. Its first nonzero digit comes 74,000 places after the decimal point.

The gain is theoretical. The proof gives no practical size threshold.

The theorem assumes synchronization. It does not apply to the four-state example. The bound is explicit in its coefficient. We cannot claim a larger gap than might be implicit in Gu’s argument.

Qiyuan (Alex) Gu (2026)    /    Our paper, Theorem 1

## 7. Where can a reset lose time?

Imagine writing down the minimum number of presses needed to rule out one state, then two, then three.

Subtract consecutive entries. Each difference measures the extra cost of ruling out one more state. Add them all and you get the shortest reset length.

A saving over many consecutive entries changes the total.

The shortest words for different entries need not extend one another. If a shortest word already clears the next target, the difference is zero. Otherwise we can append any word that shrinks its image.

Paper, section 5    /    Fast.step and save

## 8. Three places to look for a saving

In the hardest cases, at least one of three size ranges must be cheaper than the old estimate.

The ranges start when about 50%, 41% or 25% of the states remain possible. The proof lets different machines save time in different ranges.

We prove this by assuming all three ranges can be slow.

Each failed range supplies a set that keeps its size for a long time. The three lower size thresholds are 49.85%, 40.50% and 24.98%. The useful budgets are 0.0005, 0.0900 and 0.2492 times n squared. The paper gives the exact hypotheses.

Paper, Lemma 2    /    window_choice

## 9. Count pairs that take too long to merge

A slow pair is two states that no short sequence can bring together.

A long delay requires many slow pairs. But the steps along a shortest path also require many different quick pairs. Both must fit within the same set of pairs.

Counting both rules out most cases. The tricky case leaves about half the states.

The first two failed guarantees bound the size of a short image R. Gu’s degree lemma uses the third to force many slow neighbours. We keep the actual count of slow pairs between R and its complement.

Paper, sections 2 and 3    /    growth, quarter and cut_count

## 10. Why the last case breaks down

Split the states into those still possible after a chosen sequence and those outside that set.

Very few slow pairs can cross the split. So each set reached by a short continuation lies almost entirely on one side. This gives just two groups of sets.

With only two groups, Gu’s counting rule allows too few quick pairs for such a long delay.

If each side contained at least 5% of all states from the same short image, crossing slow pairs would exceed 1% of n squared. Images on the same side differ by few states. Gu’s rank count gives less than 0.45 n squared ordered quick pairs when at least 0.497 n squared are needed.

Paper, section 4    /    classify and half_cut

## 11. How the savings add up

One successful range saves at least n² / 2,000 on each of at least n / 20,000 entries.

That takes n³ / 40,000,000 off the estimate in the difficult cases. We also check every other case. The weakest guarantee across them all sets our final number.

We now know a specific amount we can subtract. The jump from cubic to quadratic is still ahead.

The machine sizes required are enormous. Our uniform coefficient comes from making all estimates compatible, including the case of tiny positive defect. The example search does not enter the proof.

Paper, section 5    /    save, exclude_edge and final_contra

## 12. What Lean verified

The worst reset length divided by n³ has a fixed ceiling in the limit.

Rmax is the worst shortest reset length at size n. The first lemma checks the number. The theorem below it combines that comparison with the main estimate. The companion theorem decimal_reset guarantees a word for each sufficiently large machine. All extension modules are reproduced across the speaker notes. The public PDF also contains the source archive, including Gu’s library. Run bash verify.sh. Research priority still needs independent review.

Formal proof    /    Faster/Decimal.lean    /    decimal_bound

~~~lean
lemma gap : 1/(10:ℝ)^74000 ≤ saving :=
  clean_gap chosen (d := 74000) (by decide +kernel)

theorem decimal_bound :
    Filter.limsup (fun n : ℕ => (Rmax n : ℝ) / (n : ℝ)^3) Filter.atTop
      ≤ 1/8 - 1/(10:ℝ)^74000 :=
  explicit_bound.trans (sub_le_sub_left gap _)
~~~
