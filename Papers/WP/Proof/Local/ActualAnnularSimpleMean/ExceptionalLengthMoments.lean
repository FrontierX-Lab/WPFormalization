import Papers.WP.Proof.Local.ActualAnnularSimpleMean.ExceptionalOrbitCuts
import Papers.WP.Proof.Spectral.ActualWPHeatExpectation.FixedCutVolumePolynomial
import Mathlib.MeasureTheory.Measure.GiryMonad
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed

/-! The continuous rank-one Mirzakhani input at the two exceptional ambient
signatures implies the bounded Borel expectation on the original WP family. -/

noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u v w z
open Set MeasureTheory
open scoped ENNReal NNReal

namespace WP.V5.AnnularMean

open WP.External WP.Critical WP.V5.Stage1.RegularizedHeat.HeatExpectation

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
  {H : HyperbolicCurveGeometry.{u, v, w} G} (T : MulticurveTopology.{u, v, w, z} G H)
  (MI : MirzakhaniIntegration G H T) {g n : ℕ} (o : T.Orbit g n 1)

/-- Mirzakhani, Invent. Math. 167 (2007), Theorem 7.1 and its cut-and-twist
proof, restricted to single waists at `(1,1)` and `(2,0)`. The ambient and cut
measures use full orbifold volume. Delecroix–Goujard–Zograf–Zorich, Remarks
3.2 and 4.9, records the correction for the separating genus-two orbit.
Each nonseparating orbit contributes one physical twist period and the
ambient half. The genus-two separating orbit contributes the product of
the two full one-holed torus volumes and the side exchange half. Only
continuous compactly supported nonnegative tests enter this input. -/
def ExceptionalWaistContinuousInput : Prop :=
  ∀ {g n : ℕ}, (g, n) = (1, 1) ∨ (g, n) = (2, 0) → ∀ (o : T.Orbit g n 1)
    (f : ℝ → ℝ≥0), Continuous f → HasCompactSupport f →
    (∫⁻ X, T.orbitSum o (fun x => (f (x 0) : ℝ≥0∞)) X ∂G.wpMeasure g n (fun _ => 0)) =
      T.coefficient o * ∫⁻ L in Ioi 0,
        (f L : ℝ≥0∞) * ENNReal.ofReal (L * (T.cut o).volumeProduct G (fun _ => L))

private theorem exceptional_waist_coefficient (hSmall : (g, n) = (1, 1) ∨ (g, n) = (2, 0)) :
    T.coefficient o = (2 : ℝ≥0∞)⁻¹ := by
  rcases hSmall with h | h
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    simp only [MulticurveTopology.coefficient, (once_punctured_torus_waist_cut T o).1,
      Nat.cast_ofNat]
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    simp only [MulticurveTopology.coefficient, (closed_genus_two_waist_cut T o).1, Nat.cast_ofNat]

private def orbitLengthKernel (X : G.Moduli g n (fun _ => 0)) : Measure ℝ :=
  Measure.sum (fun γ : {γ : Fin 1 → H.Primitive g n X // T.orbitMem o X γ} =>
    Measure.dirac (H.length (γ.val 0)))

include MI in
private theorem measurable_orbitLengthKernel : Measurable (orbitLengthKernel T o) := by
  apply Measure.measurable_of_measurable_coe
  intro s hs
  let f := s.indicator (fun _ : ℝ => (1 : ℝ≥0∞))
  have hf : Measurable (fun x : Fin 1 → ℝ => f (x 0)) :=
    (measurable_const.indicator hs).comp (measurable_pi_apply 0)
  have he : (fun X => orbitLengthKernel T o X s) = T.orbitSum o (fun x => f (x 0)) := by
    funext X
    simp only [orbitLengthKernel, Measure.sum_apply _ hs, Measure.dirac_apply' _ hs,
      MulticurveTopology.orbitSum, f]
    rfl
  rw [he]
  exact MI.orbitSum_measurable o _ hf

private def orbitLengthMeasure : Measure ℝ :=
  (G.wpMeasure g n (fun _ => 0)).bind (orbitLengthKernel T o)

include MI in
private theorem lintegral_orbitLengthMeasure (f : ℝ → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ L, f L ∂orbitLengthMeasure T o) =
      ∫⁻ X, T.orbitSum o (fun x => f (x 0)) X ∂G.wpMeasure g n (fun _ => 0) := by
  rw [orbitLengthMeasure, Measure.lintegral_bind (measurable_orbitLengthKernel T MI o).aemeasurable
    hf.aemeasurable]
  simp only [orbitLengthKernel, lintegral_sum_measure, lintegral_dirac, MulticurveTopology.orbitSum]

private def volumeWeight (L : ℝ) : ℝ :=
  L * actualCutVolumePolynomial G (T.cut o) (fun _ => L)

private theorem continuous_volumeWeight : Continuous (volumeWeight T o) :=
  continuous_id.mul ((actualCutVolumePolynomial_continuous G (T.cut o)).comp
    (continuous_pi (fun _ => continuous_id)))

private theorem volumeWeight_eq (L : ℝ) (hL : 0 ≤ L) :
    volumeWeight T o L = L * (T.cut o).volumeProduct G (fun _ => L) := by
  unfold volumeWeight
  rw [volumeProduct_eq_actualCutVolumePolynomial G (T.cut o) (T.cut_stable o) _ (fun _ => hL)]

private def cutLengthMeasure : Measure ℝ :=
  T.coefficient o • (volume.restrict (Ioi (0 : ℝ))).withDensity
    (fun L => ENNReal.ofReal (volumeWeight T o L))

private theorem lintegral_cutLengthMeasure (f : ℝ → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ L, f L ∂cutLengthMeasure T o) =
      T.coefficient o * ∫⁻ L in Ioi 0,
        f L * ENNReal.ofReal (L * (T.cut o).volumeProduct G (fun _ => L)) := by
  rw [cutLengthMeasure, lintegral_smul_measure, smul_eq_mul,
    lintegral_withDensity_eq_lintegral_mul _
      (continuous_volumeWeight T o).measurable.ennreal_ofReal hf]
  congr 1
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with L hL
  change ENNReal.ofReal (volumeWeight T o L) * f L = _
  rw [volumeWeight_eq T o L (le_of_lt hL),mul_comm]

private def waistCutoff (R L : ℝ) : ℝ≥0 :=
  ⟨min 1 (max 0 (|R|+1-|L|)), le_min zero_le_one (le_max_left _ _)⟩

private theorem continuous_waistCutoff (R : ℝ) : Continuous (waistCutoff R) :=
  (continuous_const.min (continuous_const.max (continuous_const.sub continuous_abs))).subtype_mk _

private theorem waistCutoff_off (R L : ℝ) (hL : L ∉ Icc (-(|R| + 1)) (|R| + 1)) :
    waistCutoff R L = 0 := by
  have h : |R|+1 ≤ |L| := le_of_lt (lt_of_not_ge (fun h => hL (abs_le.mp h)))
  apply Subtype.ext
  change min 1 (max 0 (|R|+1-|L|)) = (0 : ℝ)
  rw [max_eq_left (sub_nonpos.mpr h), min_eq_right zero_le_one]

private theorem compactSupport_waistCutoff (R : ℝ) : HasCompactSupport (waistCutoff R) :=
  HasCompactSupport.intro isCompact_Icc (waistCutoff_off R)

private theorem waistCutoff_eq_one (R L : ℝ) (hL : L ∈ Icc 0 R) : waistCutoff R L = 1 := by
  apply Subtype.ext
  change min 1 (max 0 (|R|+1-|L|)) = (1 : ℝ)
  rw [abs_of_nonneg (hL.1.trans hL.2), abs_of_nonneg hL.1, min_eq_left]
  exact (show (1 : ℝ) ≤ R+1-L by linarith [hL.2]).trans (le_max_right _ _)

private theorem lintegral_waistCutoff_cutLengthMeasure_ne_top (R : ℝ) :
    (∫⁻ L, (waistCutoff R L : ℝ≥0∞) ∂cutLengthMeasure T o) ≠ ∞ := by
  classical
  have hb : Measurable (fun L : ℝ => (waistCutoff R L : ℝ≥0∞)) :=
    (ENNReal.continuous_coe.comp (continuous_waistCutoff R)).measurable
  rw [cutLengthMeasure, lintegral_smul_measure, smul_eq_mul,
    lintegral_withDensity_eq_lintegral_mul _
      (continuous_volumeWeight T o).measurable.ennreal_ofReal hb]
  apply ENNReal.mul_ne_top
  · exact ENNReal.inv_ne_top.mpr (by exact_mod_cast (T.cut o).orientationStabilizerIndex_pos.ne')
  let f (L : ℝ) : ℝ := (waistCutoff R L : ℝ) * volumeWeight T o L
  let K := Icc (-(|R|+1)) (|R|+1)
  have hf : Continuous f := (continuous_subtype_val.comp (continuous_waistCutoff R)).mul
    (continuous_volumeWeight T o)
  have hInt : IntegrableOn f K := hf.integrableOn_Icc
  have hNorm := (hasFiniteIntegral_iff_norm f).mp hInt.hasFiniteIntegral
  have hfin : (∫⁻ L in K, ENNReal.ofReal (f L)) ≠ ∞ :=
    ((lintegral_mono (fun L => ENNReal.ofReal_le_ofReal (Real.le_norm_self _))).trans_lt hNorm).ne
  have hCompare : (∫⁻ L in Ioi 0, ENNReal.ofReal (volumeWeight T o L) * (waistCutoff R L : ℝ≥0∞)) ≤
      ∫⁻ L in K, ENNReal.ofReal (f L) := by
    simp_rw [← ENNReal.ofReal_coe_nnreal, mul_comm (ENNReal.ofReal (volumeWeight T o _)),
      ← ENNReal.ofReal_mul (NNReal.coe_nonneg (waistCutoff R _))]
    change (∫⁻ L in Ioi 0, ENNReal.ofReal (f L)) ≤ _
    apply (lintegral_mono' Measure.restrict_le_self (fun _ => le_rfl)).trans
    rw [← lintegral_indicator measurableSet_Icc]
    apply le_of_eq
    apply lintegral_congr
    intro L
    change ENNReal.ofReal (f L) = K.indicator (fun t => ENNReal.ofReal (f t)) L
    by_cases hL : L ∈ K
    · rw [indicator_of_mem hL]
    · rw [indicator_of_notMem hL]
      simp [f,waistCutoff_off R L hL]
  exact ne_top_of_le_ne_top hfin hCompare

include MI in
private theorem restricted_exceptional_length_measure_eq
    (hInput : ExceptionalWaistContinuousInput T) (hSmall : (g, n) = (1, 1) ∨ (g, n) = (2, 0))
    (R : ℝ) : (orbitLengthMeasure T o).restrict (Icc 0 R) =
      (cutLengthMeasure T o).restrict (Icc 0 R) := by
  let μ := orbitLengthMeasure T o
  let ν := cutLengthMeasure T o
  let b := waistCutoff R
  have hb : Measurable (fun L => (b L : ℝ≥0∞)) :=
    (ENNReal.continuous_coe.comp (continuous_waistCutoff R)).measurable
  have hTest (f : ℝ → ℝ≥0) (hf : Continuous f) (hc : HasCompactSupport f) :
      (∫⁻ L, (f L : ℝ≥0∞) ∂μ) = ∫⁻ L, (f L : ℝ≥0∞) ∂ν := by
    have hfb : Measurable (fun L => (f L : ℝ≥0∞)) := (ENNReal.continuous_coe.comp hf).measurable
    rw [lintegral_orbitLengthMeasure T MI o _ hfb, lintegral_cutLengthMeasure T o _ hfb]
    exact hInput hSmall o f hf hc
  let μb := μ.withDensity (fun L => (b L : ℝ≥0∞))
  let νb := ν.withDensity (fun L => (b L : ℝ≥0∞))
  have : IsFiniteMeasure μb := isFiniteMeasure_withDensity
    ((hTest b (continuous_waistCutoff R) (compactSupport_waistCutoff R)).trans_ne
      (lintegral_waistCutoff_cutLengthMeasure_ne_top T o R))
  have he : μb = νb := by
    apply ext_of_forall_lintegral_eq_of_IsFiniteMeasure
    intro f
    have hfc : Measurable (fun L : ℝ => (f L : ℝ≥0∞)) :=
      (ENNReal.continuous_coe.comp f.continuous).measurable
    dsimp only [μb,νb]
    rw [lintegral_withDensity_eq_lintegral_mul μ hb hfc,
      lintegral_withDensity_eq_lintegral_mul ν hb hfc]
    simpa only [Pi.mul_apply, ENNReal.coe_mul] using
      hTest (b * f) ((continuous_waistCutoff R).mul f.continuous)
        (compactSupport_waistCutoff R).mul_right
  ext U hU
  rw [Measure.restrict_apply hU, Measure.restrict_apply hU]
  have hMeas := hU.inter (measurableSet_Icc (a := (0 : ℝ)) (b := R))
  have hUnweight (m : Measure ℝ) : (m.withDensity (fun L => (b L : ℝ≥0∞))) (U ∩ Icc 0 R) =
      m (U ∩ Icc 0 R) := by
    rw [withDensity_apply _ hMeas]
    calc
      _ = ∫⁻ _ in U ∩ Icc 0 R, (1 : ℝ≥0∞) ∂m := by
        apply lintegral_congr_ae
        filter_upwards [ae_restrict_mem hMeas] with L hL
        change (waistCutoff R L : ℝ≥0∞) = 1
        rw [waistCutoff_eq_one _ _ hL.2, ENNReal.coe_one]
      _ = _ := by simp
  exact (hUnweight μ).symm.trans
    ((congrArg (fun m : Measure ℝ => m (U ∩ Icc 0 R)) he).trans (hUnweight ν))

include MI in
/-- The actual exceptional WP length-orbit integral on every finite physical
window holds for all nonnegative Borel tests. The cutoff includes exactly the
paper's endpoints. The zero endpoint contributes zero through the one physical
length Jacobian. -/
theorem actual_exceptional_rank_one_borel_lintegral
    (hInput : ExceptionalWaistContinuousInput T) (hSmall : (g, n) = (1, 1) ∨ (g, n) = (2, 0))
    (R : ℝ) (f : ℝ → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ X, T.orbitSum o (fun x => cutLengthTest 1 R x * f (x 0)) X ∂G.wpMeasure g n (fun _ => 0)) =
      T.coefficient o * ∫⁻ L in Icc 0 R,
        f L * ENNReal.ofReal (L * (T.cut o).volumeProduct G (fun _ => L)) := by
  classical
  let I := Icc (0 : ℝ) R
  let d (L : ℝ) := ENNReal.ofReal (L * (T.cut o).volumeProduct G (fun _ => L))
  have hw (x : Fin 1 → ℝ) : cutLengthTest 1 R x * f (x 0) = I.indicator f (x 0) := by
    have he : x ∈ cutLengthBox 1 R ↔ x 0 ∈ I :=
      ⟨fun h => ⟨h.1 0,h.2 0⟩,fun h => ⟨fun i => Fin.eq_zero i ▸ h.1,fun i => Fin.eq_zero i ▸ h.2⟩⟩
    by_cases hx : x 0 ∈ I
    · rw [cutLengthTest, indicator_of_mem (he.mpr hx), one_mul, indicator_of_mem hx]
    · rw [cutLengthTest, indicator_of_notMem (fun h => hx (he.mp h)), zero_mul,
        indicator_of_notMem hx]
  have hfI : Measurable (I.indicator f) := hf.indicator measurableSet_Icc
  calc
    _ = ∫⁻ L, I.indicator f L ∂orbitLengthMeasure T o := by
      rw [lintegral_orbitLengthMeasure T MI o _ hfI]
      simp_rw [hw]
    _ = ∫⁻ L, I.indicator f L ∂cutLengthMeasure T o := by
      simp only [lintegral_indicator (s := I) measurableSet_Icc, I]
      rw [restricted_exceptional_length_measure_eq T MI o hInput hSmall R]
    _ = _ := by
      rw [lintegral_cutLengthMeasure T o _ hfI]
      congr 1
      change (∫⁻ L in Ioi 0, I.indicator f L * d L) = ∫⁻ L in I, f L * d L
      rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator (s := I) measurableSet_Icc]
      apply lintegral_congr
      intro L
      by_cases hL : L ∈ I
      · rw [indicator_of_mem hL]
        by_cases hpos : 0 < L
        · rw [indicator_of_mem (mem_Ioi.mpr hpos), indicator_of_mem hL]
        · have hz : L = 0 := le_antisymm (not_lt.mp hpos) hL.1
          simp [hz,d]
      · simp [indicator_of_notMem hL]

include MI in
/-- The expected short-curve count in each exceptional physical waist orbit
is quadratically small at zero length. The estimate holds on any fixed
compact length range containing zero. -/
theorem actual_exceptional_short_waist_orbit_expectation
    (hInput : ExceptionalWaistContinuousInput T) (hSmall : (g, n) = (1, 1) ∨ (g, n) = (2, 0))
    (B : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ δ ∈ Icc 0 B,
      (∫⁻ X, T.orbitSum o (cutLengthTest 1 δ) X ∂G.wpMeasure g n (fun _ => 0)) ≤
        ENNReal.ofReal (C * δ^2) := by
  have hPoly : Continuous (fun L : ℝ => actualCutVolumePolynomial G (T.cut o) (fun _ => L)) :=
    (actualCutVolumePolynomial_continuous G (T.cut o)).comp (continuous_pi (fun _ => continuous_id))
  obtain ⟨M,hM⟩ := (isCompact_Icc : IsCompact (Icc (0 : ℝ) B)).exists_bound_of_continuousOn
    hPoly.continuousOn
  let C := max M 0
  have hC : 0 ≤ C := le_max_right _ _
  refine ⟨C,hC,?_⟩
  intro δ hδ
  have hw := actual_exceptional_rank_one_borel_lintegral T MI o hInput hSmall δ
    (fun _ => 1) measurable_const
  simp only [mul_one,one_mul] at hw
  rw [hw]
  have hcoeff : T.coefficient o ≤ 1 := by
    rw [exceptional_waist_coefficient T o hSmall]
    norm_num
  calc
    _ ≤ ∫⁻ L in Icc 0 δ, ENNReal.ofReal (L * (T.cut o).volumeProduct G (fun _ => L)) := by
      simpa only [one_mul] using mul_le_mul' hcoeff (le_refl
        (∫⁻ L in Icc 0 δ, ENNReal.ofReal (L * (T.cut o).volumeProduct G (fun _ => L))))
    _ ≤ ∫⁻ _L : ℝ in Icc 0 δ, ENNReal.ofReal (δ*C) := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem measurableSet_Icc] with L hL
      apply ENNReal.ofReal_le_ofReal
      have hvol : (T.cut o).volumeProduct G (fun _ => L) ≤ C := by
        rw [volumeProduct_eq_actualCutVolumePolynomial G (T.cut o) (T.cut_stable o) _
          (fun _ => hL.1)]
        exact (Real.le_norm_self _).trans
          ((hM L ⟨hL.1,hL.2.trans hδ.2⟩).trans (le_max_left M 0))
      exact (mul_le_mul_of_nonneg_left hvol hL.1).trans (mul_le_mul_of_nonneg_right hL.2 hC)
    _ = _ := by
      rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Icc, sub_zero,
        ← ENNReal.ofReal_mul (mul_nonneg hδ.1 hC)]
      congr 1
      ring

end WP.V5.AnnularMean
