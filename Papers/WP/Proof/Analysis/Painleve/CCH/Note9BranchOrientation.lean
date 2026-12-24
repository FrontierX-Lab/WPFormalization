import Papers.WP.Proof.Analysis.Painleve.CCH.Note9EnclosedRegion
import Papers.WP.Proof.Analysis.Painleve.CCH.Note9PositiveBasedLift
import Mathlib.Topology.Connected.TotallyDisconnected

/-! Actual negative-real base normalization and the four oriented static representatives. -/
noncomputable section
namespace WP.Analysis.PainleveOriginalContour
open Complex Set Filter Metric PainleveNativeElliptic PainleveCardano PainleveNativeNote9Graph
open PainleveNote9FullDomain PainleveNativeLowerContour
open scoped Topology

def negativePieceIndex (i : Fin 7) : Fin 7 := positivePieceIndex i.rev
def negativePieceCoordinate (i : Fin 7) (p : ℝ) : ℂ := fullPieceCoordinate (negativePieceIndex i) p
def negativePieceRoot (i : Fin 7) (s : ℂ) (p : ℝ) : ℂ := fullPieceRoot (negativePieceIndex i) s p
def negativePieceVelocity (i : Fin 7) (p : ℝ) : ℂ := fullPieceVelocity (negativePieceIndex i) p

def negativeNote9Period (s : ℂ) : ℂ :=
  ∑ i : Fin 7, ∫ p : ℝ in (0 : ℝ)..1, negativePieceRoot i s p * negativePieceVelocity i p

def negativeNote9ReciprocalPeriod (s : ℂ) : ℂ :=
  ∑ i : Fin 7, ∫ p : ℝ in (0 : ℝ)..1, negativePieceVelocity i p / negativePieceRoot i s p

lemma negativePieceIndex_table : negativePieceIndex = ![1, 2, 3, 4, 5, 6, 0] := by
  funext i
  fin_cases i <;> norm_num [negativePieceIndex, positivePieceIndex, Fin.rev]

lemma positive_negative_coordinate (i : Fin 7) (p : ℝ) :
    positivePieceCoordinate i p = negativePieceCoordinate i.rev (1 - p) := by
  simp [positivePieceCoordinate, negativePieceCoordinate, negativePieceIndex]

lemma positive_negative_root (i : Fin 7) (s : ℂ) (p : ℝ) :
    positivePieceRoot i s p = -negativePieceRoot i.rev s (1 - p) := by
  simp [positivePieceRoot, negativePieceRoot, negativePieceIndex]

lemma positive_negative_velocity (i : Fin 7) (p : ℝ) :
    positivePieceVelocity i p = -negativePieceVelocity i.rev (1 - p) := by
  simp [positivePieceVelocity, negativePieceVelocity, negativePieceIndex]

lemma negative_period_eq (s : ℂ) : negativeNote9Period s = nativeNote9CWPeriod s := by
  rw [← fullLiteralPeriod_eq]
  change (∑ i : Fin 7, fullPiecePeriod ((Fin.revPerm.trans positivePieceEquiv) i) s) = _
  exact (Fin.revPerm.trans positivePieceEquiv).sum_comp (fun i => fullPiecePeriod i s)

lemma negative_reciprocal_eq (s : ℂ) :
    negativeNote9ReciprocalPeriod s = nativeNote9CWReciprocalPeriod s := by
  rw [← fullLiteralReciprocal_eq]
  change (∑ i : Fin 7, fullPieceReciprocal ((Fin.revPerm.trans positivePieceEquiv) i) s) = _
  exact (Fin.revPerm.trans positivePieceEquiv).sum_comp (fun i => fullPieceReciprocal i s)

lemma negative_base_root (s : ℂ) : negativePieceRoot 0 s 0 = -sqrt (s - 16 / 3) := by
  change -sqrt (nativeCubic (note9Point 1 1 0) s) = _
  have he : note9Point 1 1 0 = (-4 : ℂ) := by
    rw [(note9Point_endpoints 1 1).1]
    norm_num [note9Vertex, note9X, note9Y]
  rw [he]
  congr 2
  unfold nativeCubic
  ring

lemma negativePieceRoot_square (i : Fin 7) (s : ℂ) (p : ℝ) :
    negativePieceRoot i s p ^ 2 = nativeCubic (negativePieceCoordinate i p) s :=
  fullPieceRoot_square _ s p

lemma negativePieceRoot_continuous (i : Fin 7) {s : ℂ} (hs : s ∈ note9FullDomain) :
    ContinuousOn (negativePieceRoot i s) (Icc (0 : ℝ) 1) :=
  fullPieceRoot_continuousOn _ hs

lemma negativePieceRoot_nonzero (i : Fin 7) {s : ℂ} (hs : s ∈ note9FullDomain)
    {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) : negativePieceRoot i s p ≠ 0 :=
  fullPieceRoot_ne_zero _ hs hp

/-- Ordinary continuous nonzero square roots on a connected interval have no hidden sheet switch. -/
lemma continuous_square_root_unique {F G : ℝ → ℂ}
    (hF : ContinuousOn F (Icc (0 : ℝ) 1)) (hG : ContinuousOn G (Icc (0 : ℝ) 1))
    (hG0 : ∀ p ∈ Icc (0 : ℝ) 1, G p ≠ 0)
    (hsq : ∀ p ∈ Icc (0 : ℝ) 1, F p ^ 2 = G p ^ 2) (hb : F 0 = G 0) :
    EqOn F G (Icc (0 : ℝ) 1) := by
  have hc : ContinuousOn (fun p ↦ F p / G p) (Icc (0 : ℝ) 1) := hF.div hG hG0
  have hm : MapsTo (fun p ↦ F p / G p) (Icc (0 : ℝ) 1) ({1, -1} : Set ℂ) := by
    intro p hp
    have he : (F p / G p) ^ 2 = 1 := by
      rw [div_pow, hsq p hp, div_self (pow_ne_zero 2 (hG0 p hp))]
    simpa only [mem_insert_iff, mem_singleton_iff] using sq_eq_one_iff.mp he
  intro p hp
  have he := isPreconnected_Icc.constant_of_mapsTo
    ((Set.finite_singleton (-1 : ℂ)).insert 1).isDiscrete
    hc hm hp (show (0 : ℝ) ∈ Icc 0 1 by norm_num)
  rw [hb, div_self (hG0 0 (by norm_num))] at he
  exact (div_eq_one_iff_eq (hG0 p hp)).mp he

/-- The actual negative-root piece satisfies the generic path uniqueness hypotheses. -/
lemma negative_piece_root_unique (i : Fin 7) {s : ℂ} (hs : s ∈ note9FullDomain)
    {F : ℝ → ℂ} (hF : ContinuousOn F (Icc (0 : ℝ) 1))
    (hsq : ∀ p ∈ Icc (0 : ℝ) 1, F p ^ 2 = nativeCubic (negativePieceCoordinate i p) s)
    (hb : F 0 = negativePieceRoot i s 0) : EqOn F (negativePieceRoot i s) (Icc 0 1) := by
  apply continuous_square_root_unique hF (negativePieceRoot_continuous i hs)
    (fun _ hp ↦ negativePieceRoot_nonzero i hs hp) _ hb
  intro p hp
  rw [hsq p hp, negativePieceRoot_square]

lemma negativePieceRoot_join (i : Fin 6) {s : ℂ} (hs : s ∈ note9FullDomain) :
    negativePieceRoot i.castSucc s 1 = negativePieceRoot i.succ s 0 := by
  have hh := positivePieceRoot_join i.succ.rev hs
  have he : positiveNextIndex i.succ.rev = i.castSucc.rev := by
    fin_cases i <;> norm_num [positiveNextIndex, Fin.rev]
  rw [he, positive_negative_root, positive_negative_root] at hh
  simpa only [Fin.rev_rev, sub_self, sub_zero, neg_inj] using hh.symm

/-- The whole actual based lift is unique from ordinary square/continuity/join/base data. -/
lemma negative_whole_lift_unique {s : ℂ} (hs : s ∈ note9FullDomain)
    {F : Fin 7 → ℝ → ℂ} (hF : ∀ i, ContinuousOn (F i) (Icc (0 : ℝ) 1))
    (hS : ∀ i p, p ∈ Icc (0 : ℝ) 1 → F i p ^ 2 = nativeCubic (negativePieceCoordinate i p) s)
    (hJ : ∀ i : Fin 6, F i.castSucc 1 = F i.succ 0)
    (hB : F 0 0 = negativePieceRoot 0 s 0) :
    ∀ i : Fin 7, EqOn (F i) (negativePieceRoot i s) (Icc (0 : ℝ) 1) := by
  have h0 := negative_piece_root_unique 0 hs (hF 0) (hS 0) hB
  have h1 : EqOn (F 1) (negativePieceRoot 1 s) (Icc (0 : ℝ) 1) := by
    apply negative_piece_root_unique 1 hs (hF 1) (hS 1)
    have hj := hJ 0
    have hg := negativePieceRoot_join (0 : Fin 6) hs
    norm_num at hj hg
    rw [← hj, h0 (show (1 : ℝ) ∈ Icc 0 1 by norm_num), hg]
  have h2 : EqOn (F 2) (negativePieceRoot 2 s) (Icc (0 : ℝ) 1) := by
    apply negative_piece_root_unique 2 hs (hF 2) (hS 2)
    have hj := hJ 1
    have hg := negativePieceRoot_join (1 : Fin 6) hs
    norm_num at hj hg
    rw [← hj, h1 (show (1 : ℝ) ∈ Icc 0 1 by norm_num), hg]
  have h3 : EqOn (F 3) (negativePieceRoot 3 s) (Icc (0 : ℝ) 1) := by
    apply negative_piece_root_unique 3 hs (hF 3) (hS 3)
    have hj := hJ 2
    have hg := negativePieceRoot_join (2 : Fin 6) hs
    norm_num at hj hg
    rw [← hj, h2 (show (1 : ℝ) ∈ Icc 0 1 by norm_num), hg]
  have h4 : EqOn (F 4) (negativePieceRoot 4 s) (Icc (0 : ℝ) 1) := by
    apply negative_piece_root_unique 4 hs (hF 4) (hS 4)
    have hj := hJ 3
    have hg := negativePieceRoot_join (3 : Fin 6) hs
    norm_num at hj hg
    rw [← hj, h3 (show (1 : ℝ) ∈ Icc 0 1 by norm_num), hg]
  have h5 : EqOn (F 5) (negativePieceRoot 5 s) (Icc (0 : ℝ) 1) := by
    apply negative_piece_root_unique 5 hs (hF 5) (hS 5)
    have hj := hJ 4
    have hg := negativePieceRoot_join (4 : Fin 6) hs
    norm_num at hj hg
    rw [← hj, h4 (show (1 : ℝ) ∈ Icc 0 1 by norm_num), hg]
  have h6 : EqOn (F 6) (negativePieceRoot 6 s) (Icc (0 : ℝ) 1) := by
    apply negative_piece_root_unique 6 hs (hF 6) (hS 6)
    have hj := hJ 5
    have hg := negativePieceRoot_join (5 : Fin 6) hs
    norm_num at hj hg
    rw [← hj, h5 (show (1 : ℝ) ∈ Icc 0 1 by norm_num), hg]
  intro i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5
  · exact h6

lemma reference_base_sqrt (sigma : ℝ) (hs : sigma < 0) :
    sqrt ((sigma : ℂ) - 16 / 3) = (Real.sqrt (16 / 3 - sigma) : ℂ) * I := by
  have hn : 0 ≤ (16 / 3 - sigma : ℝ) := by linarith
  have he : ((Real.sqrt (16 / 3 - sigma) : ℂ) * I) ^ 2 = (sigma : ℂ) - 16 / 3 := by
    rw [mul_pow, Complex.I_sq, ← Complex.ofReal_pow, Real.sq_sqrt hn]
    push_cast
    ring
  rw [← he]
  apply lowerSqrt_square_upper_quadrant
  · simp
  · simp

lemma positive_base_reference_limit {sigma : ℝ} (hs : sigma ∈ Ioo (-4 / 3 : ℝ) 0) :
    Tendsto (fun s ↦ positivePieceRoot 0 s 0) (𝓝[note9FullDomain] (sigma : ℂ))
      (𝓝 ((Real.sqrt (16 / 3 - sigma) : ℂ) * I)) := by
  have hc : Continuous (fun s : ℂ ↦ s - 16 / 3) := by fun_prop
  have hh := hc.continuousAt.tendsto.mono_left
    (show 𝓝[note9FullDomain] (sigma : ℂ) ≤ 𝓝 (sigma : ℂ) from nhdsWithin_le_nhds)
  have hu : ∀ᶠ s : ℂ in 𝓝[note9FullDomain] (sigma : ℂ), 0 ≤ (s - 16 / 3).im := by
    filter_upwards [self_mem_nhdsWithin] with s h
    simpa using h.1.le
  have hz : 0 ≤ ((sigma : ℂ) - 16 / 3).im := by simp
  have hl := lowerSqrt_tendsto_of_upper hh hu hz
  simpa only [positive_base_root, reference_base_sqrt sigma hs.2] using hl

lemma negative_base_reference_limit {sigma : ℝ} (hs : sigma ∈ Ioo (-4 / 3 : ℝ) 0) :
    Tendsto (fun s ↦ negativePieceRoot 0 s 0) (𝓝[note9FullDomain] (sigma : ℂ))
      (𝓝 (-((Real.sqrt (16 / 3 - sigma) : ℂ) * I))) := by
  simpa only [negative_base_root, positive_base_root] using (positive_base_reference_limit hs).neg

lemma reference_phase_three_pi : exp (3 * (Real.pi : ℂ) / 2 * I) = -I := by
  have he : 3 * (Real.pi : ℂ) / 2 * I = Real.pi * I + (Real.pi / 2 : ℂ) * I := by ring
  rw [he, exp_add, Complex.exp_pi_mul_I, Complex.exp_pi_div_two_mul_I]
  ring

/-- Exact cumulative arg(P)=3π at the real left-of-all-roots base, hence arg(R)=3π/2. -/
lemma negative_base_reference_phase {sigma : ℝ} (hs : sigma ∈ Ioo (-4 / 3 : ℝ) 0) :
    Tendsto (fun s ↦ negativePieceRoot 0 s 0) (𝓝[note9FullDomain] (sigma : ℂ))
      (𝓝 ((Real.sqrt (16 / 3 - sigma) : ℂ) * exp (3 * (Real.pi : ℂ) / 2 * I))) := by
  rw [reference_phase_three_pi]
  simpa [mul_neg] using negative_base_reference_limit hs

/-- Flip the root but retain the CW coordinate and velocity, as a distinct actual representative. -/
def flippedCWPeriod (s : ℂ) : ℂ :=
  ∑ i : Fin 7, ∫ p : ℝ in (0 : ℝ)..1, (-negativePieceRoot i s p) * negativePieceVelocity i p

def flippedCWReciprocal (s : ℂ) : ℂ :=
  ∑ i : Fin 7, ∫ p : ℝ in (0 : ℝ)..1, negativePieceVelocity i p / (-negativePieceRoot i s p)

/-- Retain the negative root sheet after reversing coordinates, by flipping the positive lift. -/
def negativeCCWPeriod (s : ℂ) : ℂ :=
  ∑ i : Fin 7, ∫ p : ℝ in (0 : ℝ)..1, (-positivePieceRoot i s p) * positivePieceVelocity i p

def negativeCCWReciprocal (s : ℂ) : ℂ :=
  ∑ i : Fin 7, ∫ p : ℝ in (0 : ℝ)..1, positivePieceVelocity i p / (-positivePieceRoot i s p)

lemma flippedCW_period_eq (s : ℂ) : flippedCWPeriod s = -nativeNote9CWPeriod s := by
  simp only [flippedCWPeriod, neg_mul, intervalIntegral.integral_neg, Finset.sum_neg_distrib]
  rw [← negative_period_eq]
  rfl

lemma flippedCW_reciprocal_eq (s : ℂ) :
    flippedCWReciprocal s = -nativeNote9CWReciprocalPeriod s := by
  simp only [flippedCWReciprocal, div_neg, intervalIntegral.integral_neg, Finset.sum_neg_distrib]
  rw [← negative_reciprocal_eq]
  rfl

lemma negativeCCW_period_eq (s : ℂ) : negativeCCWPeriod s = -nativeNote9CWPeriod s := by
  simp only [negativeCCWPeriod, neg_mul, intervalIntegral.integral_neg, Finset.sum_neg_distrib]
  rw [← positiveNote9Period_eq]
  rfl

lemma negativeCCW_reciprocal_eq (s : ℂ) :
    negativeCCWReciprocal s = -nativeNote9CWReciprocalPeriod s := by
  simp only [negativeCCWReciprocal, div_neg, intervalIntegral.integral_neg, Finset.sum_neg_distrib]
  rw [← positiveNote9ReciprocalPeriod_eq]
  rfl

end WP.Analysis.PainleveOriginalContour
