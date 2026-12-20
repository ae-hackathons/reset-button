import Faster.Barrier

/-!
Pair coverage permits an unbounded number of images and an exceptional
set of ordered pairs. These hypotheses concern transitions alone.
-/
open Finset Filter Topology
namespace Cerny.Bridge
universe w
variable {Q α : Type*} [Fintype Q] [DecidableEq Q] {δ : Q → α → Q}
open scoped Classical

/-- Both endpoints occur together after some common input. -/
def Together (δ : Q → α → Q) (R : Finset Q) (e : Q × Q) :=
  ∃ z : List α, e.1 ∈ img δ R z ∧ e.2 ∈ img δ R z

/-- Uniformly sample one of r short words, with repetition allowed.
Except for at most s ordered pairs, every co-occurring pair must
appear with probability at least 1/c. -/
def Fractional (δ : Q → α → Q) (R : Finset Q) (s c : ℕ) :=
  ∃ r : ℕ, 1 ≤ r ∧ ∃ words : Fin r → List α, (∀ j, (words j).length ≤ s) ∧
    ∃ B : Finset (Q × Q), B.card ≤ s ∧
      ∀ e : Q × Q, Together δ R e → e.1 ≠ e.2 → e ∉ B →
        r ≤ c * (univ.filter fun j => e.1 ∈ img δ R (words j) ∧ e.2 ∈ img δ R (words j)).card

omit [Fintype Q] in
lemma averaging {r s c : ℕ} (hr : 1 ≤ r) (X : Finset (Q × Q)) (P : Fin r → Finset (Q × Q))
    (hs : s ≤ X.card) (h : ∀ e ∈ X, r ≤ c * (univ.filter fun j => e ∈ P j).card) :
    ∃ j, s ≤ c*(P j).card := by
  have a : ∑ _e ∈ X, r ≤ ∑ e ∈ X, c * (univ.filter fun j => e ∈ P j).card :=
    sum_le_sum h
  simp only [sum_const,smul_eq_mul,card_filter,← mul_sum] at a
  rw [sum_comm] at a
  have b : ∑ j, (∑ e ∈ X, if e ∈ P j then 1 else 0 : ℕ) ≤ ∑ j, (P j).card := by
    apply sum_le_sum
    intro j _
    rw [← card_filter]
    exact card_le_card (fun e he => (mem_filter.mp he).2)
  have low := (Nat.mul_le_mul_right r hs).trans (a.trans (Nat.mul_le_mul_left c b))
  by_contra! bad
  have ne : (univ : Finset (Fin r)).Nonempty := ⟨⟨0,hr⟩,mem_univ _⟩
  have q : ∑ j, c*(P j).card < ∑ _j : Fin r, s := sum_lt_sum_of_nonempty ne (fun j _ => bad j)
  rw [← mul_sum,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,mul_comm r] at q
  exact (not_lt_of_ge low) q

theorem fractional_count {R : Finset Q} {s c : ℕ}
    (sy : Synchronizing δ) (fr : Fractional δ R s c)
    (incomp : ∃ A : Finset Q, A ⊆ R ∧ 2 ≤ A.card ∧ Hard δ A s) :
    ∃ w : List α, w.length ≤ s ∧ s ≤ c*(pairsE δ s (img δ R w)).card := by
  obtain ⟨A,sub,ha,hard⟩ := incomp
  obtain ⟨r,hr,words,l,B,hB,pr⟩ := fr
  let G := (pairsE δ s univ).filter (Together δ R)
  have comp : ∃ w : List α, (img δ A w).card < A.card := by
    obtain ⟨v,hv⟩ := sy
    obtain ⟨x,hx,y,hy,hxy⟩ := Finset.one_lt_card.mp (by omega : 1 < A.card)
    exact ⟨v,card_img_lt_of_ne hx hy hxy (hv x y)⟩
  obtain ⟨τ,_,⟨w,hwl,hc⟩,⟨C⟩⟩ := exists_chain δ A comp
  have st : s ≤ τ := by
    by_contra! bad
    exact (ne_of_lt hc) (hard w (by omega))
  have lb := C.two_mul_le_of_mem s st G (by
    intro i hi hi'
    have h : C.sets i ⊆ img δ R (C.word i) := by rw [C.sets_eq];exact img_mono sub _
    have x := h (C.mem1 i hi)
    have y := h (C.mem2 i hi)
    have m := (C.merge i hi).mono (by omega : τ-i ≤ s)
    exact ⟨mem_filter.mpr ⟨mem_pairsE.mpr ⟨⟨mem_univ _,mem_univ _⟩,C.ne i hi,m⟩,C.word i,x,y⟩,
      mem_filter.mpr ⟨mem_pairsE.mpr ⟨⟨mem_univ _,mem_univ _⟩,(C.ne i hi).symm,m.symm⟩,
        C.word i,y,x⟩⟩)
  have hx : s ≤ (G \ B).card := by
    have : G.card ≤ (G \ B).card + B.card := card_le_card_sdiff_add_card
    omega
  obtain ⟨j,hj⟩ := averaging (c:=c) hr (G \ B) (fun j => pairsE δ s (img δ R (words j))) hx (by
    intro e he
    obtain ⟨a,b⟩ := mem_sdiff.mp he
    obtain ⟨f,t⟩ := mem_filter.mp a
    have d := (mem_pairsE.mp f).2
    refine (pr e t d.1 b).trans (Nat.mul_le_mul_left _ (card_le_card ?_))
    intro i hi
    exact mem_filter.mpr ⟨mem_univ _,mem_pairsE.mpr ⟨(mem_filter.mp hi).2,d⟩⟩)
  exact ⟨words j,l j,hj⟩

/-- For every large, quickly reached R, a distribution on short continuations
covers pairs that can subsequently co-occur. The number of words is unrestricted. -/
def PairSpread (A : AutSeq.{w}) :=
  ∀ k i : ℕ, 1 ≤ k → k ≤ i → ∃ c H : ℕ, 1 ≤ c ∧ 1 ≤ H ∧
    ∀ᶠ m in atTop, ∀ v : List (A.α m), v.length ≤ time (A.n m) H →
      A.n m ≤ k*(img (A.δ m) univ v).card →
      Fractional (A.δ m) (img (A.δ m) univ v) (time (A.n m) (2*i)) c

theorem contradiction {k i c H n : ℕ} (hk : 1 ≤ k) (hi : 8*k ≤ i)
    (hc : 1 ≤ c) (hn : n = Fintype.card Q) (nb : 2*i ≤ n)
    (hH : 4*i*c ≤ H) (sy : Synchronizing δ) (bad : ¬ Short δ k)
    (v : List α) (hv : v.length ≤ time n H)
    (thin : ∀ u : List α, u.length ≤ time n (2*i) →
      H * M δ (img δ univ (v++u)) (time n (2*i)) < n)
    (fr : Fractional δ (img δ univ v) (time n (2*i)) c) : False := by
  have np : 0 < n := by omega
  have hin := mt (cheap sy hk (by omega)) bad
  push Not at hin
  obtain ⟨A,ha,h⟩ := hin
  have hA : 2 ≤ A.card := by
    by_contra! h'
    have := Nat.mul_le_mul_left (8*k) (show A.card ≤ 1 by omega)
    omega
  let s := time n (2*i)
  have ci : 4*i ≤ H := (Nat.le_mul_of_pos_right _ hc).trans hH
  have a := time_anti n (by omega : 0 < 8*k) (show 8*k ≤ H by omega)
  have b := time_anti n (by omega : 0 < 8*k) (show 8*k ≤ 2*i by omega)
  rw [← hn] at h
  have eq : (img δ A v).card = A.card := le_antisymm (card_img_le _ _) (h v (by omega))
  have hard : Hard δ (img δ A v) s := by
    intro u hu
    rw [← img_append,eq]
    exact le_antisymm (card_img_le _ _) (h _ (by rw [List.length_append];omega))
  obtain ⟨u,hu,num⟩ := fractional_count sy fr
    ⟨img δ A v,img_mono (subset_univ _) _,by omega,hard⟩
  rw [← img_append] at num
  let d := M δ (img δ univ (v++u)) s
  have upper : s ≤ c*(n*d) := by
    have p := pairs_bound (δ:=δ) (img δ univ (v++u)) s
    rw [← hn] at p
    exact num.trans (Nat.mul_le_mul_left _ p)
  have lt : 4*i*c*d < n := lt_of_le_of_lt (Nat.mul_le_mul_right d hH) (thin u hu)
  have sn : n ≤ s := time_large (by omega) nb
  have st : n^2 < 2*i*(s+1) := Nat.lt_mul_div_succ _ (by omega)
  have h1 := Nat.mul_le_mul_left (2*i) (show s+1 ≤ 2*s by omega)
  nlinarith only [st,h1,Nat.mul_le_mul_left (4*i) upper,Nat.mul_lt_mul_of_pos_left lt np]

theorem spread_subcubic (A : AutSeq.{w}) (big : Tendsto A.n atTop atTop)
    (spread : PairSpread A) :
    Tendsto (fun m => (rt (A.δ m) : ℝ)/(A.n m : ℝ)^3) atTop (𝓝 0) := by
  by_contra fail
  obtain ⟨k,hk,i,hi,persist⟩ := obstruction_to_subcubic A big fail
  obtain ⟨c,H,hc,hH,cov⟩ := spread (8*k) i (by omega) hi
  let D := H + 4*i*c
  obtain ⟨m,⟨bad,v,hv,rank,thin⟩,all,nb⟩ := ((persist D (by unfold D;omega)).and_eventually
    (cov.and (big.eventually (eventually_ge_atTop (2*i))))).exists
  exact contradiction hk hi hc rfl nb (Nat.le_add_left _ _) (A.sync m) bad v hv thin
    (all v (hv.trans (time_anti _ hH (Nat.le_add_right _ _))) rank)

end Cerny.Bridge
