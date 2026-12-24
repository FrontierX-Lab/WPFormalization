import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.OriginalParabolicGreenClassDecomposition
import Papers.WP.Proof.Geometry.DirichletArea

/-! The real initial parabolic Green row is genuinely integrable against
compactly supported cutoff functions on the original quotient. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Metric MeasureTheory WP.Geometry.HyperbolicModel
open WP.Geometry.HyperbolicDirichlet WP.V5.Spectral.ActualCuspCountProof
open scoped UpperHalfPlane MatrixGroups Topology

namespace WP.V5.Spectral.SchulzeExact

variable (Γ : Subgroup SL(2, ℝ))

private abbrev ParabolicElement :=
  {a : Γ // (a : SL(2, ℝ)).val.IsParabolic}

private theorem parabolic_element_ne_one (a : ParabolicElement Γ) : a.val ≠ 1 := by
  intro he
  have hp := a.property
  rw [he] at hp
  exact hp.1 ⟨1, by simp⟩

private def parabolicGreenTerm (s : ℝ) (a : ParabolicElement Γ) (z : ℍ) : ℝ :=
  (freeHyperbolicGreenProfile (s : ℂ) (dist z (a.val • z))).re

variable [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

omit [DiscreteTopology Γ] in
private theorem continuous_parabolicGreenTerm (a : ParabolicElement Γ) (s : ℝ) (hs : 1 < s) :
    Continuous (parabolicGreenTerm Γ s a) := by
  let A : SL(2, ℝ) := a.val
  let T (z : ℍ) := dist z (A • z)
  have hT : Continuous T := continuous_id.dist (continuous_const_smul A)
  refine continuous_iff_continuousAt.mpr fun z => ?_
  have hd : 0 < T z := by
    apply dist_pos.mpr
    intro he
    apply parabolic_element_ne_one Γ a
    exact IsCancelSMul.right_cancel _ _ z (by rw [one_smul]; exact he.symm)
  have hG : ContinuousAt (freeHyperbolicGreenProfile (s : ℂ)) (T z) :=
    (free_hyperbolic_green_profile_hasDerivAt s (T z) (zero_lt_one.trans hs) hd).continuousAt
  have hGT : ContinuousAt ((freeHyperbolicGreenProfile (s : ℂ)) ∘ T) z :=
    hG.comp hT.continuousAt
  have hRe : ContinuousAt Complex.re ((freeHyperbolicGreenProfile (s : ℂ)) (T z)) :=
    Complex.continuous_re.continuousAt
  exact ContinuousAt.comp (f := freeHyperbolicGreenProfile (s : ℂ) ∘ T)
    (x := z) (g := Complex.re) hRe hGT

private theorem parabolic_green_row_bounded (s : ℝ) (hs : 1 < s) (o : ℍ) (R : ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ z ∈ closedBall o R, ‖originalParabolicGreenDiagonal Γ s z‖ ≤ B := by
  classical
  let d (a : ParabolicElement Γ) := dist o (a.val • o)
  let T := 2 * R + Real.log 4
  choose M hM using fun a : ParabolicElement Γ =>
    (isCompact_closedBall o R).exists_bound_of_continuousOn
      (continuous_parabolicGreenTerm Γ a s hs).continuousOn
  obtain ⟨C,hC,hTail⟩ := free_hyperbolic_green_exp_bound s hs
  let E (a : ParabolicElement Γ) := if d a ≤ T then max (M a) 0 else 0
  let A := C * Real.exp (s * (2*R))
  let U (a : ParabolicElement Γ) := E a + A * Real.exp (-s * d a)
  have hSmall : (Function.support E).Finite := by
    apply ((FreeLoops.finite_bounded_deck_displacement Γ o T).preimage
      (f := Subtype.val) Subtype.val_injective.injOn).subset
    intro a ha
    change d a ≤ T
    by_contra h
    exact ha (ite_eq_right h)
  have hU : Summable U := (summable_of_hasFiniteSupport hSmall).add
    (((actual_deck_displacement_exponential_mass Γ o s hs).subtype _).mul_left A)
  have hU₀ (a : ParabolicElement Γ) : 0 ≤ U a := by
    unfold U E A
    split <;> positivity
  refine ⟨∑' a, U a, tsum_nonneg hU₀, fun z hz => ?_⟩
  have hBound (a : ParabolicElement Γ) : ‖parabolicGreenTerm Γ s a z‖ ≤ U a := by
    by_cases ha : d a ≤ T
    · refine (hM a z hz).trans ?_
      rw [show U a = max (M a) 0 + A * Real.exp (-s * d a) by simp only [U,E,ite_eq_left ha]]
      exact (le_max_left _ _).trans (le_add_of_nonneg_right (by positivity))
    · let t := dist z (a.val • z)
      have hd : d a ≤ t + 2 * R := by
        have h₁ := dist_triangle o z (a.val • o)
        have h₂ := dist_triangle z (a.val • z) (a.val • o)
        have h₃ : dist (a.val • z) (a.val • o) = dist z o :=
          (OrbitSurface.isometry_action Γ a.val).dist_eq _ _
        have hL : dist o z ≤ R := by rw [dist_comm]; exact hz
        have hR : dist z o ≤ R := hz
        dsimp only [d,t]
        linarith
      have ht : Real.log 4 ≤ t := by dsimp only [T] at ha; linarith only [hd,lt_of_not_ge ha]
      calc
        _ ≤ ‖freeHyperbolicGreenProfile (s : ℂ) t‖ :=
          by simpa only [Real.norm_eq_abs,parabolicGreenTerm] using
            Complex.abs_re_le_norm (freeHyperbolicGreenProfile (s : ℂ) t)
        _ ≤ C * Real.exp (-s * t) := hTail _ ht
        _ ≤ C * Real.exp (s * (2*R) - s * d a) := by
          apply mul_le_mul_of_nonneg_left _ hC
          apply Real.exp_le_exp.mpr
          nlinarith only [mul_nonneg (zero_lt_one.trans hs).le (sub_nonneg.mpr hd)]
        _ = U a := by
          dsimp only [U,E,A]
          rw [ite_eq_right ha,zero_add,sub_eq_add_neg,Real.exp_add,← mul_assoc,neg_mul]
  have hFs : Summable (fun a : ParabolicElement Γ => ‖parabolicGreenTerm Γ s a z‖) :=
    hU.of_nonneg_of_le (fun _ => norm_nonneg _) hBound
  change ‖∑' a : ParabolicElement Γ, parabolicGreenTerm Γ s a z‖ ≤ _
  exact (norm_tsum_le_tsum_norm hFs).trans (hFs.tsum_le_tsum hBound hU)

omit [DiscreteTopology Γ] in
private theorem parabolic_conjugate_iff (g a : Γ) :
    (a : SL(2, ℝ)).val.IsParabolic ↔
      ((g*a*g⁻¹ : Γ) : SL(2, ℝ)).val.IsParabolic := by
  have hClass (b : Γ) : (b : SL(2, ℝ)).val.IsParabolic ↔
      b ≠ 1 ∧ |Matrix.trace (b : SL(2, ℝ)).val| = 2 := by
    constructor
    · intro h
      exact ⟨parabolic_element_ne_one Γ ⟨b,h⟩,matrix_parabolic_trace _ h⟩
    · rintro ⟨h,ht⟩
      exact (sl_parabolic_iff_trace Γ b h).mpr ht
  rw [hClass a,hClass (g*a*g⁻¹)]
  simp only [Subgroup.coe_mul,Subgroup.coe_inv,Axial.trace_conjugate]
  refine and_congr_left' ?_
  change a ≠ 1 ↔ (MulAut.conj g) a ≠ 1
  refine not_congr ⟨?_,?_⟩
  · intro h
    rw [h,map_one]
  · intro h
    apply (MulAut.conj g).injective
    rw [h,map_one]

omit [DiscreteTopology Γ] in
private theorem parabolic_green_row_smul (s : ℝ) (g : Γ) (z : ℍ) :
    originalParabolicGreenDiagonal Γ s (g • z) = originalParabolicGreenDiagonal Γ s z := by
  let e : ParabolicElement Γ ≃ ParabolicElement Γ :=
    (MulAut.conj g).toEquiv.subtypeEquiv (parabolic_conjugate_iff Γ g)
  change (∑' a : ParabolicElement Γ, parabolicGreenTerm Γ s a (g • z)) =
    ∑' a : ParabolicElement Γ, parabolicGreenTerm Γ s a z
  rw [← e.tsum_eq]
  apply tsum_congr
  intro a
  apply congrArg (fun d : ℝ => (freeHyperbolicGreenProfile (s : ℂ) d).re)
  change dist (g • z) ((g*a.val*g⁻¹ : Γ) • (g • z)) = dist z (a.val • z)
  rw [mul_smul,mul_smul,inv_smul_smul,(OrbitSurface.isometry_action Γ g).dist_eq]

/-- Bounded measurable compactly supported cutoff weights have integrable
true parabolic Green rows with the original quotient measure. -/
theorem original_parabolic_green_compact_bounded_weight_integrable (s : ℝ) (hs : 1 < s)
    (w : OrbitSurface Γ → ℝ) (hw : Measurable w) (N : ℝ)
    (hN : ∀ p, ‖w p‖ ≤ N) (hK : HasCompactSupport w) :
    IntegrableOn (fun z => w (OrbitSurface.projection Γ z) * originalParabolicGreenDiagonal Γ s z)
      (OrbitSurface.fundamentalDomain Γ) := by
  let o := UpperHalfPlane.I
  let D := dirichletCell Γ o
  let V (z : ℍ) := w (OrbitSurface.projection Γ z)
  let F (z : ℍ) := V z * originalParabolicGreenDiagonal Γ s z
  have hFmeas : Measurable F := by
    apply (hw.comp (OrbitSurface.measurable_projection Γ)).mul
    exact Measurable.tsum (fun a : ParabolicElement Γ =>
      (continuous_parabolicGreenTerm Γ a s hs).measurable)
  have hInv (g : Γ) (z : ℍ) : F (g • z) = F z := by
    dsimp only [F,V]
    rw [OrbitSurface.projection_smul,parabolic_green_row_smul]
  apply ((OrbitSurface.isFundamentalDomain Γ).integrableOn_iff
    (isFundamentalDomain_dirichletCell Γ o) hInv).mpr
  obtain ⟨R,hR⟩ := hK.isBounded.subset_closedBall (OrbitSurface.projection Γ o)
  obtain ⟨M,hM,hB⟩ := parabolic_green_row_bounded Γ s hs o R
  let B := closedBall o R
  have hN₀ : 0 ≤ N := (norm_nonneg _).trans (hN (OrbitSurface.projection Γ o))
  have hOutside (z : ℍ) (hz : z ∈ D) (hBz : z ∉ B) : F z = 0 := by
    have hV : V z = 0 := by
      by_contra he
      have hSupp : OrbitSurface.projection Γ z ∈ tsupport w := subset_tsupport w he
      exact hBz (dirichletLift_subset_closedBall Γ o (tsupport w) R hR ⟨hz,hSupp⟩)
    simp [F,hV]
  have hIntB : IntegrableOn F B := by
    have hConst : IntegrableOn (fun _ : ℍ => N * M) B :=
      integrableOn_const (isCompact_closedBall o R).measure_lt_top.ne
    refine hConst.mono' hFmeas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem (isClosed_closedBall.measurableSet : MeasurableSet B)] with z hz
    rw [show F z = V z * originalParabolicGreenDiagonal Γ s z from rfl,norm_mul]
    exact mul_le_mul (hN _) (hB z hz) (norm_nonneg _) hN₀
  have hIndicator : IntegrableOn (B.indicator F) D :=
    (integrable_indicator_iff isClosed_closedBall.measurableSet).mpr
      (hIntB.mono_measure Measure.restrict_le_self)
  apply hIndicator.congr_fun _ (isClosed_dirichletCell Γ o).measurableSet
  intro z hz
  by_cases hBz : z ∈ B
  · exact indicator_of_mem hBz _
  · rw [indicator_of_notMem hBz,hOutside z hz hBz]

/-- Compactly supported continuous original quotient cutoffs have
integrable true parabolic Green rows. -/
theorem original_parabolic_green_compact_weight_integrable (s : ℝ) (hs : 1 < s)
    (w : OrbitSurface Γ → ℝ) (hw : Continuous w) (hK : HasCompactSupport w) :
    IntegrableOn (fun z => w (OrbitSurface.projection Γ z) * originalParabolicGreenDiagonal Γ s z)
      (OrbitSurface.fundamentalDomain Γ) := by
  obtain ⟨N,hN⟩ := hK.exists_bound_of_continuousOn hw.continuousOn
  apply original_parabolic_green_compact_bounded_weight_integrable Γ s hs w hw.measurable
    (max N 0) _ hK
  intro x
  by_cases hx : x ∈ tsupport w
  · exact (hN x hx).trans (le_max_left _ _)
  · have h0 : w x = 0 := by
      by_contra he
      exact hx (subset_tsupport w he)
    simp [h0]

/-- The compact-cutoff integral of the complete actual parabolic diagonal
is exactly the series of its individually integrable weighted class rows. -/
theorem original_parabolic_green_compact_weight_integral_class_sum (s : ℝ) (hs : 1 < s)
    (w : OrbitSurface Γ → ℝ) (hw : Continuous w) (hK : HasCompactSupport w) :
    let row (C : OriginalParabolicGreenClasses Γ) (z : ℍ) :=
      w (OrbitSurface.projection Γ z) *
        ∑' d : {b : Γ // ∃ g : Γ, b = g*(originalParabolicGreenRepresentative Γ C)*g⁻¹},
          (freeHyperbolicGreenProfile (s : ℂ) (dist z (d.val • z))).re
    (∀ C, IntegrableOn (row C) (OrbitSurface.fundamentalDomain Γ)) ∧
      (∫ z in OrbitSurface.fundamentalDomain Γ,
        w (OrbitSurface.projection Γ z) * originalParabolicGreenDiagonal Γ s z) =
      ∑' C, ∫ z in OrbitSurface.fundamentalDomain Γ, row C z :=
  original_parabolic_green_weighted_integral_class_sum Γ s hs w hw.measurable
    (original_parabolic_green_compact_weight_integrable Γ s hs w hw hK)

end WP.V5.Spectral.SchulzeExact
