import Faster.Save
/- Portions adapted from Cerny/Final18.lean and Main18.lean by Qiyuan (Alex) Gu, Apache 2.0. This version handles whole endpoint intervals. -/
open Filter Topology Finset
namespace Cerny.Faster
universe u
variable {A : AutSeq.{u}} {𝓕 : Ultrafilter ℕ}
open SeqData

lemma edge_integral {c : ℝ} (h : Edge c) (hc : 0 ≤ c) (hc' : c ≤ 1) :
    (∫ x in (0:ℝ)..(1-c), gc c x) ≤ 1/8 + 1/10000000000 := by
  rw [integral_gc_eq hc hc' (by linarith)]
  have hs := mul_nonneg hc (sq_nonneg (max (1-2*c) 0))
  rcases h with h | ⟨h,_⟩
  · nlinarith only [hs, mul_nonneg (sq_nonneg c) hc, mul_le_mul_of_nonneg_left hc' hc,h]
  · have hh : c^2 ≤ 1 := by nlinarith
    nlinarith only [hs, mul_le_mul_of_nonneg_left h (sq_nonneg c),hh]

lemma usable (D : SeqData A 𝓕) (seed : ∀ k, A.n k ≤ (D.Su k).L)
    (b : Scale) (c : ℝ)
    (hclim : Tendsto (fun k => (D.Cdef k : ℝ) / A.n k) (𝓕 : Filter ℕ) (𝓝 c))
    (h : c ≤ 100000*b.fee ∨ 1/2-1/10000000000 ≤ c) :
    ∀ᶠ k in (𝓕 : Filter ℕ), ∃ i p, Window i p ∧ Fast (A.δ k) i p := by
  have hp : 0 < b.H := lt_of_lt_of_le (by decide) b.big
  have hr : (0:ℝ) < b.H := by exact_mod_cast hp
  have cond : ∀ᶠ k in (𝓕 : Filter ℕ),
      1000*b.H*Dmax (A.δ k) (A.n k) ≤ A.n k ∨
      6*A.n k ≤ 1000*Dmax (A.δ k) (A.n k^2/b.H) := by
    rcases h with h|h
    · have hs : c < 1/(1000*(b.H:ℝ)) := by
        apply lt_of_le_of_lt h
        unfold Scale.fee
        field_simp
        norm_num
      filter_upwards [hclim.eventually (gt_mem_nhds hs),D.n_ge 1] with k hc hn
      left
      have hnpos : (0:ℝ) < A.n k := by exact_mod_cast hn
      have hcr := (div_lt_div_iff₀ hnpos (show (0:ℝ)<1000*b.H by positivity)).mp hc
      have hnat : 1000*b.H*D.Cdef k ≤ A.n k := by
        exact_mod_cast (show 1000*(b.H:ℝ)*D.Cdef k ≤ A.n k by linarith)
      apply le_trans _ hnat
      apply Nat.mul_le_mul_left
      obtain ⟨y, hy, hd⟩ := Dmax_spec (δ := A.δ k) (A.n k)
      have h1 := (D.Su k).hopt y (hy.trans (seed k))
      have h2 := card_img_add_defi (δ := A.δ k) y
      unfold SeqData.Cdef
      simp only [AutSeq.n_def] at hd ⊢
      have : (D.Su k).m = (img (A.δ k) univ (D.Su k).v).card := rfl
      omega
    · have hs : 6/1000 < c := by linarith
      filter_upwards [hclim.eventually (lt_mem_nhds hs),D.n_ge 1,
        D.hL (1/b.H) (by positivity)] with k hc hn hl
      right
      have hnpos : (0:ℝ) < A.n k := by exact_mod_cast hn
      have hcr := (lt_div_iff₀ hnpos).mp hc
      have hnat : 6*A.n k ≤ 1000*D.Cdef k := by
        exact_mod_cast (show 6*(A.n k:ℝ) ≤ 1000*D.Cdef k by linarith)
      apply le_trans hnat
      apply Nat.mul_le_mul_left
      have len : (D.Su k).L ≤ A.n k^2/b.H := by
        rw [Nat.le_div_iff_mul_le hp]
        rw [div_mul_eq_mul_div,one_mul,le_div_iff₀ hr] at hl
        exact_mod_cast hl
      exact le_Dmax ((D.Su k).hv.trans len)
  filter_upwards [cond,D.n_ge (1000*b.H^2),D.n_ge 1] with k hd hn hn'
  have : Nonempty (A.Q k) := Fintype.card_pos_iff.mp hn'
  rcases window_choice b (A.sc k) (A.sync k) hn hd with f | f | f
  · exact ⟨_,_,Or.inl ⟨rfl,rfl⟩,f⟩
  · exact ⟨_,_,Or.inr (Or.inl ⟨rfl,rfl⟩),f⟩
  · exact ⟨_,_,Or.inr (Or.inr ⟨rfl,rfl⟩),f⟩

set_option maxHeartbeats 1400000 in
theorem exclude_edge (D : SeqData A 𝓕) (seed : ∀ k, A.n k ≤ (D.Su k).L)
    {b : Scale} (c : ℝ)
    (hclim : Tendsto (fun k => (D.Cdef k : ℝ) / A.n k) (𝓕 : Filter ℕ) (𝓝 c))
    (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (hh : c ≤ 100000*b.fee ∨ (1/2-1/10000000000 ≤ c ∧ c ≤ 1/2+1/10000000000))
    (bad : Bad A 𝓕 b) : False := by
  have hf := b.tiny
  have he : Edge c := hh.imp_left (by intro h;linarith)
  have hu := usable D seed b c hclim (hh.imp_right And.left)
  let ε : ℝ := 1/10000000000
  have eps : 0 < ε := by unfold ε;norm_num
  have top : c ≤ 1/2 + ε := by unfold ε;rcases he with h|h <;> linarith
  have hint := edge_integral he hc0 hc1
  have near := hclim.eventually (Ioo_mem_nhds (show c-ε < c by linarith) (show c < c+ε by linarith))
  have ev : ∀ᶠ k in (𝓕 : Filter ℕ), False := by
    filter_upwards [hu, D.step_unif c hclim hc0 hc1 ε ε eps eps, near, D.hL 1 (by norm_num),
      D.n_ge 1000000000000, bad.weaken ε (by unfold ε;linarith)] with k win st hnear hL hn hb
    have : Nonempty (A.Q k) := Fintype.card_pos_iff.mp (show 0 < A.n k by omega)
    obtain ⟨i,p,hw,fast⟩ := win
    set n := A.n k
    set a := D.Cdef k
    have nbig : (1000000000000:ℝ) ≤ n := by exact_mod_cast hn
    have np : (0:ℝ) < n := by linarith
    have ha : 1000*a ≤ 501*n := by
      have f := (div_lt_iff₀ np).mp hnear.2
      have haux : c + ε ≤ 501/1000 := by unfold ε at *; linarith only [top]
      exact_mod_cast (show 1000*(a:ℝ) ≤ 501*(n:ℝ) by
        have up : (a:ℝ) < 501/1000 * (n:ℝ) := f.trans_le (mul_le_mul_of_nonneg_right haux np.le)
        linarith only [up])
    have s := save (A.sync k) (show n = Fintype.card (A.Q k) from rfl)
      (by omega) ha he hc0 hc1 eps (by unfold ε;norm_num) hw fast st
    have hcost : (lam (A.δ k) a:ℝ) ≤ (D.Su k).L := by exact_mod_cast D.lamC_le k
    have hx : (((n-a:ℕ):ℝ)/n) = 1 - (a:ℝ)/n := by
      rw [Nat.cast_sub (show a ≤ n by omega),sub_div,div_self np.ne']
    have hclose := integral_gc_close hc0 hc1 (a := ((n-a:ℕ):ℝ)/n) (b := 1-c)
      (by positivity) (by linarith)
    have hdist : |((n-a:ℕ):ℝ)/n-(1-c)| ≤ ε := by
      rw [hx,abs_le];constructor <;> linarith only [hnear.1,hnear.2]
    have cap : (∫ x in (0:ℝ)..(((n-a:ℕ):ℝ)/n), gc c x) ≤ 1/8 + 2*ε := by
      unfold ε at *;linarith only [hdist,hclose,hint,eps]
    have pay := mul_le_mul_of_nonneg_left cap (show (0:ℝ) ≤ (n:ℝ)^3 by positivity)
    have n3 := mul_le_mul_of_nonneg_right nbig (sq_nonneg (n:ℝ))
    unfold ε at s hb pay
    linarith only [n3,s,hb,pay,hL,hcost,pow_pos np 3]
  exact ev.exists.choose_spec

end Cerny.Faster
