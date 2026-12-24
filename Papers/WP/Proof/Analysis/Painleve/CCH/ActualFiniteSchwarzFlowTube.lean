import Papers.WP.Proof.Analysis.Painleve.CCH.ActualGlobalSchwarzInverseFlow
import Mathlib.Topology.MetricSpace.Thickening

/-! Uniform compact tubes are consequences of a finite genuine image segment. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace WP.Analysis.PainleveGlobalSlowFlow
open Complex Set Filter Metric MeasureTheory
open PainleveGlobalPeriods PainleveGlobalUnivalence PainleveUnboundedSchwarz
open PainleveCardano PainleveNote9FullDomain PainleveOriginalSchwarz
open PainleveBulkAdiabatic PainleveBulkSchwarzPhase PainleveOriginalBulkQ
open PainlevePositivePrefix PainleveNativeElliptic PainleveCompactReturn
open scoped _root_.Topology

def inverseSlowState (s z : ℂ) (t : ℝ) : PrefixState :=
  slowState (inverseSlowS s z t) (inverseSlowZ s z t)

def globalSlowField (y : PrefixState) : PrefixState :=
  ![-2 * globalOriginalJ (y 0) / y 1, globalOriginalL (y 0)]

lemma globalSlowField_eq_local {y : PrefixState} (hy : y 0 ∈ note9FullDomain) :
    globalSlowField y = slowField y := by
  ext i
  fin_cases i
  · change -2 * globalOriginalJ (y 0) / y 1 = -2 * positiveNote9Period (y 0) / y 1
    rw [(globalOriginal_pair_eq_local hy).1]
  · change globalOriginalL (y 0) = positiveNote9ReciprocalPeriod (y 0)
    exact globalOriginalL_eq_local hy

lemma inverseSlowState_initial {s : ℂ} (hs : s ∈ upperParameterDomain) (z : ℂ) :
    inverseSlowState s z 0 = slowState s z := by
  rw [inverseSlowState, inverseSlowS_initial hs, inverseSlowZ_initial hs]

lemma inverseSlowState_hasDerivAt {s z : ℂ} {t : ℝ} (hs : s ∈ upperParameterDomain)
    (hz : z ≠ 0) (ht : affineSchwarzClock s z t ∈ schwarzImage) :
    HasDerivAt (inverseSlowState s z) (globalSlowField (inverseSlowState s z t)) t := by
  apply hasDerivAt_pi.mpr
  intro i
  fin_cases i
  · change HasDerivAt (inverseSlowS s z)
      (-2 * globalOriginalJ (inverseSlowS s z t) / inverseSlowZ s z t) t
    exact inverseSlowS_hasDerivAt hs hz ht
  · change HasDerivAt (inverseSlowZ s z) (globalOriginalL (inverseSlowS s z t)) t
    exact inverseSlowZ_hasDerivAt hs hz ht

lemma affineSchwarzClock_continuous (s z : ℂ) : Continuous (affineSchwarzClock s z) := by
  unfold affineSchwarzClock
  fun_prop

lemma inverseSlowS_continuousOn {s z : ℂ} {T : ℝ}
    (hpath : ∀ t ∈ Icc (0 : ℝ) T, affineSchwarzClock s z t ∈ schwarzImage) :
    ContinuousOn (inverseSlowS s z) (Icc (0 : ℝ) T) :=
  schwarzInverse_continuousOn.comp (affineSchwarzClock_continuous s z).continuousOn hpath

lemma inverseSlowZ_continuousOn {s z : ℂ} {T : ℝ}
    (hpath : ∀ t ∈ Icc (0 : ℝ) T, affineSchwarzClock s z t ∈ schwarzImage) :
    ContinuousOn (inverseSlowZ s z) (Icc (0 : ℝ) T) :=
  continuousOn_const.div
    (globalOriginalJ_analytic.continuousOn.comp (inverseSlowS_continuousOn hpath)
      (fun t ht => inverseSlowS_memH (hpath t ht)))
    (fun t ht => globalOriginalJ_ne_zero (inverseSlowS_memH (hpath t ht)))

/-- Every finite affine segment IN the real image has a genuine compact inverse image in H. -/
theorem inverse_segment_compact {s z : ℂ} {T : ℝ}
    (hpath : ∀ t ∈ Icc (0 : ℝ) T, affineSchwarzClock s z t ∈ schwarzImage) :
    IsCompact (inverseSlowS s z '' Icc (0 : ℝ) T) ∧
      inverseSlowS s z '' Icc (0 : ℝ) T ⊆ upperParameterDomain := by
  refine ⟨isCompact_Icc.image_of_continuousOn (inverseSlowS_continuousOn hpath), ?_⟩
  rintro _ ⟨t, ht, rfl⟩
  exact inverseSlowS_memH (hpath t ht)

/-- The positive distances and period bounds are CONSTRUCTED, not Wanted tube fields. -/
theorem exists_inverse_segment_tube {s z : ℂ} {T : ℝ} (hs : s ∈ upperParameterDomain)
    (hz : z ≠ 0)
    (hpath : ∀ t ∈ Icc (0 : ℝ) T, affineSchwarzClock s z t ∈ schwarzImage) :
    ∃ r M : ℝ, 0 < r ∧ 0 < M ∧ ∀ t ∈ Icc (0 : ℝ) T,
      2 * r ≤ (inverseSlowS s z t).im ∧ 2 * r ≤ ‖inverseSlowZ s z t‖ ∧
      ‖inverseSlowS s z t‖ ≤ M ∧ ‖inverseSlowZ s z t‖ ≤ M ∧
      ‖globalOriginalJ (inverseSlowS s z t)‖ ≤ M ∧
      ‖globalOriginalL (inverseSlowS s z t)‖ ≤ M := by
  have hS := inverseSlowS_continuousOn hpath
  have hZ := inverseSlowZ_continuousOn hpath
  have hJ := globalOriginalJ_analytic.continuousOn.comp hS
    (fun t ht => inverseSlowS_memH (hpath t ht))
  have hL : ContinuousOn (fun t => globalOriginalL (inverseSlowS s z t)) (Icc (0 : ℝ) T) :=
    continuousOn_const.mul (globalOriginalJ_analytic.deriv.continuousOn.comp hS
      (fun t ht => inverseSlowS_memH (hpath t ht)))
  obtain ⟨rS, hrS, hSepS⟩ := isCompact_Icc.exists_forall_le'
    (Complex.continuous_im.comp_continuousOn hS)
    (fun t ht => inverseSlowS_memH (hpath t ht))
  obtain ⟨rZ, hrZ, hSepZ⟩ := isCompact_Icc.exists_forall_le' hZ.norm
    (fun t ht => norm_pos_iff.mpr (inverseSlowZ_ne_zero hs hz (hpath t ht)))
  obtain ⟨BS, hBS⟩ := isCompact_Icc.exists_bound_of_continuousOn hS
  obtain ⟨BZ, hBZ⟩ := isCompact_Icc.exists_bound_of_continuousOn hZ
  obtain ⟨BJ, hBJ⟩ := isCompact_Icc.exists_bound_of_continuousOn hJ
  obtain ⟨BL, hBL⟩ := isCompact_Icc.exists_bound_of_continuousOn hL
  dsimp only [Function.comp_apply] at hBJ
  let r := min rS rZ / 2
  let M := |BS| + |BZ| + |BJ| + |BL| + 1
  have hr : 0 < r := div_pos (lt_min hrS hrZ) (by norm_num)
  have hM : 0 < M := by dsimp [M]; positivity
  refine ⟨r, M, hr, hM, ?_⟩
  intro t ht
  have hsr : 2 * r ≤ rS := by dsimp [r]; linarith [min_le_left rS rZ]
  have hzr : 2 * r ≤ rZ := by dsimp [r]; linarith [min_le_right rS rZ]
  refine ⟨hsr.trans (hSepS t ht), hzr.trans (hSepZ t ht), ?_, ?_, ?_, ?_⟩
  all_goals dsimp [M]; linarith [hBS t ht, hBZ t ht, hBJ t ht, hBL t ht,
    le_abs_self BS, le_abs_self BZ, le_abs_self BJ, le_abs_self BL,
    abs_nonneg BS, abs_nonneg BZ, abs_nonneg BJ, abs_nonneg BL]

lemma state_tube_in_H {s z : ℂ} {t r : ℝ} (hr : 0 < r)
    (hS : 2 * r ≤ (inverseSlowS s z t).im) (hZ : 2 * r ≤ ‖inverseSlowZ s z t‖)
    {u : PrefixState} (hu : ‖u - inverseSlowState s z t‖ ≤ r) :
    u 0 ∈ upperParameterDomain ∧ r ≤ ‖u 1‖ := by
  have h₀ := (norm_le_pi_norm (u - inverseSlowState s z t) 0).trans hu
  have h₁ := (norm_le_pi_norm (u - inverseSlowState s z t) 1).trans hu
  change ‖u 0 - inverseSlowS s z t‖ ≤ r at h₀
  change ‖u 1 - inverseSlowZ s z t‖ ≤ r at h₁
  have him := (abs_le.mp ((Complex.abs_im_le_norm _).trans h₀)).1
  simp only [Complex.sub_im] at him
  have hn := norm_sub_norm_le (inverseSlowZ s z t) (u 1)
  rw [norm_sub_rev] at hn
  exact ⟨by change 0 < (u 0).im; linarith, by linarith⟩


/-- A compact family of true affine clocks extends by one uniform positive time.
The new compact image set is constructed from the old one and actual domain openness. -/
theorem exists_uniform_affine_extension {ι : Type*} {a W : ℝ} (ha : 0 ≤ a) (hW : 0 < W)
    (K : Set ℂ) (hK : IsCompact K) (hKD : K ⊆ schwarzImage)
    (s z : ι → ℂ) (P : ι → Prop)
    (hω : ∀ i, P i → ‖48 * (Real.pi : ℂ) * I / (5 * flowProduct (s i) (z i))‖ ≤ W)
    (hpath : ∀ i, P i → ∀ t ∈ Icc (0 : ℝ) a, affineSchwarzClock (s i) (z i) t ∈ K) :
    ∃ h : ℝ, 0 < h ∧ ∃ L : Set ℂ, IsCompact L ∧ L ⊆ schwarzImage ∧
      ∀ i, P i → ∀ t ∈ Icc (0 : ℝ) (a + h), affineSchwarzClock (s i) (z i) t ∈ L := by
  obtain ⟨δ₀, hδ₀, hc⟩ := hK.exists_isCompact_cthickening
  obtain ⟨δ₁, hδ₁, hd⟩ := hK.exists_cthickening_subset_open schwarzImage_isOpen hKD
  let δ := min δ₀ δ₁
  have hδ : 0 < δ := lt_min hδ₀ hδ₁
  let L := cthickening δ K
  have hLc : IsCompact L := hc.of_isClosed_subset isClosed_cthickening
    (cthickening_mono (min_le_left _ _) K)
  have hLD : L ⊆ schwarzImage := (cthickening_mono (min_le_right _ _) K).trans hd
  let h := δ / (W + 1)
  have hh : 0 < h := div_pos hδ (by linarith)
  refine ⟨h, hh, L, hLc, hLD, ?_⟩
  intro i hi t ht
  by_cases hta : t ≤ a
  · exact self_subset_cthickening (δ := δ) K (hpath i hi t ⟨ht.1, hta⟩)
  · have hat : a < t := lt_of_not_ge hta
    apply mem_cthickening_of_dist_le _ (affineSchwarzClock (s i) (z i) a) δ K
      (hpath i hi a ⟨ha, le_rfl⟩)
    have heq : affineSchwarzClock (s i) (z i) t - affineSchwarzClock (s i) (z i) a =
        (48 * (Real.pi : ℂ) * I / (5 * flowProduct (s i) (z i))) * ((t - a : ℝ) : ℂ) := by
      dsimp [affineSchwarzClock]
      push_cast
      ring
    rw [dist_eq_norm, heq, norm_mul, norm_real, Real.norm_eq_abs, abs_of_pos (sub_pos.mpr hat)]
    calc
      _ ≤ W * h := mul_le_mul (hω i hi) (by linarith [ht.2])
        (sub_nonneg.mpr hat.le) hW.le
      _ ≤ δ := by
        have hhδ : h * (W + 1) = δ := by dsimp [h]; field_simp
        nlinarith

end WP.Analysis.PainleveGlobalSlowFlow
