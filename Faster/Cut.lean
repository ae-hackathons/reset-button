import Cerny
/- Adapted from the degree count in Cerny/Section6.lean by Qiyuan (Alex) Gu, Apache 2.0. This version keeps the crossing count. -/

/-!
A cut estimate for transitions between two large short images.
The proof of cut_count adapts Qiyuan (Alex) Gu's Cerny/Section6.lean,
licensed under Apache 2.0. We retain the exact crossing term.
-/
open Finset
namespace Cerny
namespace Faster
variable {Q α : Type*} [Fintype Q] [DecidableEq Q] {δ : Q → α → Q}
open scoped Classical

abbrev far (δ : Q → α → Q) (t : ℕ) (x z : Q) := z ≠ x ∧ ¬ Mergeable δ t x z

noncomputable def cut (δ : Q → α → Q) (t : ℕ) (X Y : Finset Q) :=
  ∑ x ∈ X, (Y.filter (far δ t x)).card

lemma cut_swap (t : ℕ) (X Y : Finset Q) : cut δ t X Y = cut δ t Y X :=
  sum_card_filter_symm (far δ t) (fun _ _ h => ⟨h.1.symm,fun h' => h.2 h'.symm⟩) X Y

omit [Fintype Q] in
lemma cut_mono {t : ℕ} {A B X Y : Finset Q} (a : A ⊆ X) (b : B ⊆ Y) :
    cut δ t A B ≤ cut δ t X Y := by
  unfold cut
  exact (sum_le_sum (fun x (_ : x ∈ A) => card_le_card (filter_subset_filter (far δ t x) b))).trans
    (sum_le_sum_of_subset a)

lemma cut_count (Su : Setup δ) (hsc : StronglyConnected δ) [Nonempty Q] (t Dlow : ℕ)
    (hslow : ∀ u : List α, u.length ≤ Su.P → ∀ y ∈ img δ Su.R u,
      Dlow ≤ ((img δ Su.R u).filter (fun z => z ≠ y ∧ ¬ Mergeable δ (t + Su.P) y z)).card)
    (hE : 2 * t ≤ (pairsE δ t univ).card) :
    2 * t + Fintype.card Q * Dlow + cut δ t (univ \ Su.R) Su.R
      ≤ Fintype.card Q * (Fintype.card Q - 1) := by
  classical
  set n := Fintype.card Q
  let Fq : Q → Finset Q := fun q => univ.filter (fun z => z ≠ q ∧ ¬ Mergeable δ t q z)
  let Eq : Q → Finset Q := fun q => univ.filter (fun z => z ≠ q ∧ Mergeable δ t q z)
  have hEF : ∀ q, (Eq q).card + (Fq q).card = n - 1 := by
    intro q
    have h1 := card_filter_add_card_filter_not (s := univ.filter (fun z => z ≠ q))
      (fun z => Mergeable δ t q z)
    have e1 : (univ.filter (fun z => z ≠ q)).filter (fun z => Mergeable δ t q z) = Eq q := by
      ext z; simp [Eq]
    have e2 : (univ.filter (fun z => z ≠ q)).filter (fun z => ¬ Mergeable δ t q z) = Fq q := by
      ext z; simp [Fq]
    have e3 : (univ.filter (fun z => z ≠ q)).card = n - 1 := by
      rw [filter_ne' univ q, card_erase_of_mem (mem_univ q), card_univ]
    rw [e1, e2, e3] at h1
    exact h1
  -- the fast pairs
  have hEsum : (pairsE δ t univ).card ≤ ∑ q, (Eq q).card := by
    have hsub : pairsE δ t univ ⊆ univ.biUnion (fun q => (Eq q).image (Prod.mk q)) := by
      intro pq hpq
      rw [mem_pairsE] at hpq
      rw [mem_biUnion]
      exact ⟨pq.1, mem_univ _, mem_image.2 ⟨pq.2, by simp [Eq, Ne.symm hpq.2.1, hpq.2.2],
        Prod.mk.eta⟩⟩
    exact (card_le_card hsub).trans (card_biUnion_le.trans (sum_le_sum (fun q _ => card_image_le)))
  -- slow degrees are large
  have hFq : ∀ q, Dlow ≤ (Fq q).card := by
    intro q
    obtain ⟨u, hu, hq⟩ := Su.cover hsc q
    refine (hslow u hu q hq).trans (card_le_card ?_)
    intro z hz
    rw [mem_filter] at hz
    simp only [Fq, mem_filter, mem_univ, true_and]
    exact ⟨hz.2.1, fun hm => hz.2.2 (hm.mono (by omega))⟩
  have hFqR : ∀ x ∈ Su.R, Dlow ≤ (Su.R.filter (fun z => z ≠ x ∧ ¬ Mergeable δ t x z)).card := by
    intro x hx
    have := hslow [] (by simp) x (by simpa using hx)
    rw [img_nil] at this
    refine this.trans (card_le_card ?_)
    intro z hz
    rw [mem_filter] at hz ⊢
    exact ⟨hz.1, hz.2.1, fun hm => hz.2.2 (hm.mono (by omega))⟩
  -- split the slow degrees
  have hsplit : ∀ q, (Fq q).card = (Su.R.filter (fun z => z ≠ q ∧ ¬ Mergeable δ t q z)).card +
      ((univ \ Su.R).filter (fun z => z ≠ q ∧ ¬ Mergeable δ t q z)).card := by
    intro q
    rw [← card_union_of_disjoint]
    · congr 1; ext z; by_cases hz : z ∈ Su.R <;> simp [Fq, hz]
    · rw [disjoint_left]; intro z h1 h2; simp at h1 h2; exact h2.1 h1.1
  have hsym : ∀ a b, (fun x z => z ≠ x ∧ ¬ Mergeable δ t x z) a b →
      (fun x z => z ≠ x ∧ ¬ Mergeable δ t x z) b a := by
    intro a b ⟨h1, h2⟩; exact ⟨Ne.symm h1, fun hm => h2 hm.symm⟩
  have hdc := sum_card_filter_symm (fun x z => z ≠ x ∧ ¬ Mergeable δ t x z) hsym Su.R (univ \ Su.R)
  have htot : ∑ q, (Fq q).card = ∑ x ∈ Su.R, (Fq x).card + ∑ q ∈ univ \ Su.R, (Fq q).card := by
    rw [← sum_union (disjoint_sdiff), union_sdiff_of_subset (subset_univ _)]
  have hR1 : ∑ x ∈ Su.R, (Fq x).card ≥ Su.m * Dlow +
      ∑ q ∈ univ \ Su.R, (Su.R.filter (fun z => z ≠ q ∧ ¬ Mergeable δ t q z)).card := by
    have : ∑ x ∈ Su.R, (Fq x).card = ∑ x ∈ Su.R, (Su.R.filter (fun z => z ≠ x ∧ ¬ Mergeable δ t x z)).card +
        ∑ x ∈ Su.R, ((univ \ Su.R).filter (fun z => z ≠ x ∧ ¬ Mergeable δ t x z)).card := by
      rw [← sum_add_distrib]; exact sum_congr rfl (fun x _ => hsplit x)
    rw [this]
    have h1 : Su.m * Dlow ≤ ∑ x ∈ Su.R, (Su.R.filter (fun z => z ≠ x ∧ ¬ Mergeable δ t x z)).card := by
      calc Su.m * Dlow = ∑ x ∈ Su.R, Dlow := by simp [Setup.m]
        _ ≤ _ := sum_le_sum hFqR
    have h2 := hdc
    omega
  have hR2 : ∑ q ∈ univ \ Su.R, (Fq q).card ≥ (n - Su.m) * Dlow := by
    calc (n - Su.m) * Dlow = ∑ q ∈ univ \ Su.R, Dlow := by
          simp [card_univ_sdiff, n, Setup.m]
      _ ≤ _ := sum_le_sum (fun q _ => hFq q)
  have hall : ∑ q, ((Eq q).card + (Fq q).card) = n * (n - 1) := by
    simp_rw [hEF]; simp [n]
  rw [sum_add_distrib] at hall
  have hmn : Su.m ≤ n := Su.m_le_card
  have e4 : n * Dlow = Su.m * Dlow + (n - Su.m) * Dlow := by
    rw [← Nat.add_mul]; congr 1; omega
  have extra : Su.m * Dlow + cut δ t (univ \ Su.R) Su.R ≤ ∑ x ∈ Su.R, (Fq x).card := by
    simpa only [cut,far] using hR1
  omega

omit [Fintype Q] in
/-- If a short image straddles the cut, the smaller side pays for
many crossing pairs, even when neither side is a clique. -/
lemma crossing {t d : ℕ} {Y A B : Finset Q} (ha : A ⊆ Y) (h : Y ⊆ A ∪ B)
    (hs : ∀ x ∈ Y, d ≤ (Y.filter (far δ t x)).card) :
    A.card * (d - A.card) ≤ cut δ t A B := by
  have pt (x) (hx : x ∈ A) : d - A.card ≤ (B.filter (far δ t x)).card := by
    have sub : Y.filter (far δ t x) ⊆ A ∪ B.filter (far δ t x) := by
      intro y hy
      have ⟨a,b⟩ := mem_filter.mp hy
      rcases mem_union.mp (h a) with g | g
      · exact mem_union_left _ g
      · exact mem_union_right _ (mem_filter.mpr ⟨g,b⟩)
    have aux := (hs _ (ha hx)).trans ((card_le_card sub).trans (card_union_le _ _))
    omega
  simpa only [sum_const, smul_eq_mul, cut] using sum_le_sum pt

lemma split_image {t d n : ℕ} {R Y : Finset Q}
    (hs : ∀ x ∈ Y, d ≤ (Y.filter (far δ t x)).card)
    (hy : 1000 * Y.card ≤ 515 * n)
    (hd : 493 * n ≤ 1000 * d)
    (hc : 1000 * cut δ t (univ \ R) R ≤ 10 * n^2) (hn : 0 < n) :
    20 * (Y \ R).card < n ∨ 20 * (Y ∩ R).card < n := by
  by_contra! bad
  let A := Y \ R
  let B := Y ∩ R
  have a : A ⊆ univ \ R := sdiff_subset_sdiff (subset_univ _) le_rfl
  have b : B ⊆ R := inter_subset_right
  have e : Y ⊆ A ∪ B := by unfold A B; intro y; simp; tauto
  have size : A.card + B.card = Y.card := card_sdiff_add_card_inter _ _
  have hcut := (Nat.mul_le_mul_left 1000 (cut_mono (δ := δ) (t := t) a b)).trans hc
  have edge (X Z : Finset Q) (hx : X ⊆ Y) (hz : Y ⊆ X ∪ Z)
      (l : n ≤ 20 * X.card) (hsmall : 2000 * X.card ≤ 515 * n)
      (cap : 1000 * cut δ t X Z ≤ 10 * n^2) : False := by
    have le := (Nat.mul_le_mul_left 1000 (crossing hx hz hs)).trans cap
    have v : 460 * n ≤ 2000 * (d - X.card) := by omega
    have w := Nat.mul_le_mul l v
    nlinarith only [w,le,Nat.mul_pos hn hn]
  by_cases h : A.card ≤ B.card
  · exact edge A B sdiff_subset e bad.1 (by omega) hcut
  · rw [union_comm] at e
    rw [cut_swap] at hcut
    exact edge B A inter_subset_left e bad.2 (by omega) hcut
end Faster
end Cerny
