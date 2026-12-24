import Papers.WP.Proof.Spectral.Cusps.ActualCuspPullback
import Papers.WP.Proof.Spectral.Cusps.ActualCuspAtlasCompleteness
import Papers.WP.Proof.Geometry.ActualFilledNormal.NormalizedCuspLift
import Papers.WP.Proof.Geometry.UnitCuspGeometry
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-! The width-one Fourier zero mode on the original quotient is
unchanged by replacing the complete geometric cusp atlas. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Task2.CriticalMoving.Cusps

open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps
open WP.Geometry.HyperbolicMargulis
open WP.V5.Stage1.RegularizedHeat.CuspAtlasCount
open WP.V5.Spectral.ActualFilledNormal

variable {Γ : Subgroup SL(2,ℝ)} [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
  (C D : CuspAtlas Γ)

omit [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] in
private theorem generator_action (j : Fin C.count) (z : ℍ) :
    (C.generator j : SL(2,ℝ)) • (C.scaling j • z) = C.scaling j • ((1 : ℝ) +ᵥ z) := by
  have h := signed_unipotent_action _ _ (generator_inFrame Γ C j) z
  have he := congrArg (fun w : ℍ => C.scaling j • w) h
  simpa only [inFrame,mul_smul,smul_inv_smul] using he

omit [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] in
private theorem generator_inverse_action (j : Fin C.count) (z : ℍ) :
    (C.generator j : SL(2,ℝ))⁻¹ • (C.scaling j • z) = C.scaling j • ((-1 : ℝ) +ᵥ z) := by
  simpa only [zpow_neg_one, Int.cast_neg, Int.cast_one, mul_one] using
    framed_parabolic_zpow (C.scaling j) (C.generator j) 1 (generator_inFrame Γ C j) (-1) z

/-- Matching the primitive unoriented cusp label gives an affine
period change at the same height, on the original quotient itself. -/
theorem actual_horocyclePoint_of_same_cuspClass (i : Fin C.count) (j : Fin D.count)
    (h : cuspClass Γ C i = cuspClass Γ D j) :
    ∃ (ε a : ℝ), (ε = 1 ∨ ε = -1) ∧ ∀ x y,
      horocyclePoint Γ (D.scaling j) (ε*x+a) y = horocyclePoint Γ (C.scaling i) x y := by
  obtain ⟨g,hg⟩ := (parabolicCuspClass_eq_iff Γ
    ⟨C.generator i,generator_primitive Γ C i⟩
    ⟨D.generator j,generator_primitive Γ D j⟩).mp h
  let T : SL(2,ℝ) := (D.scaling j)⁻¹ * (g : SL(2,ℝ)) * C.scaling i
  let F : ℍ ≃ᵢ ℍ :=
    { toEquiv := ⟨fun z => T • z,fun z => T⁻¹ • z,inv_smul_smul T,smul_inv_smul T⟩
      isometry_toFun := isometry_smul ℍ T }
  have hF (z : ℍ) : F z = (D.scaling j)⁻¹ • ((g : SL(2,ℝ)) • (C.scaling i • z)) := by
    change T • z = _
    simp only [T,mul_smul]
  obtain ⟨ε,hε,hShift⟩ : ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧
      ∀ z : ℍ, (g : SL(2,ℝ)) • ((C.generator i : SL(2,ℝ)) • (C.scaling i • z)) =
        D.scaling j • (ε +ᵥ F z) := by
    rcases hg with hg | hg
    · refine ⟨1, Or.inl rfl, fun z => ?_⟩
      change D.generator j = g * C.generator i * g⁻¹ at hg
      have hEq : g * C.generator i = D.generator j * g := by rw [hg]; group
      have hMat := congrArg (fun a : Γ => (a : SL(2,ℝ))) hEq
      simp only [Subgroup.coe_mul] at hMat
      calc
        _ = ((D.generator j : SL(2,ℝ)) * (g : SL(2,ℝ))) • (C.scaling i • z) := by
          rw [← mul_smul, hMat]
        _ = (D.generator j : SL(2,ℝ)) • (D.scaling j • F z) := by
          rw [mul_smul, hF, smul_inv_smul]
        _ = _ := generator_action D j (F z)
    · refine ⟨-1, Or.inr rfl, fun z => ?_⟩
      change D.generator j = g * (C.generator i)⁻¹ * g⁻¹ at hg
      have hEq : g * C.generator i = (D.generator j)⁻¹ * g := by rw [hg]; group
      have hMat := congrArg (fun a : Γ => (a : SL(2,ℝ))) hEq
      simp only [Subgroup.coe_mul, Subgroup.coe_inv] at hMat
      calc
        _ = ((D.generator j : SL(2,ℝ))⁻¹ * (g : SL(2,ℝ))) • (C.scaling i • z) := by
          rw [← mul_smul, hMat]
        _ = (D.generator j : SL(2,ℝ))⁻¹ • (D.scaling j • F z) := by
          rw [mul_smul, hF, smul_inv_smul]
        _ = _ := generator_inverse_action D j (F z)
  have hDeck (z : ℍ) : F ((1 : ℝ) +ᵥ z) = ε +ᵥ F z := by
    rw [hF,← generator_action C i z,hShift,inv_smul_smul]
  let a := (F UpperHalfPlane.I).re
  refine ⟨ε,a,hε,fun x y => ?_⟩
  have hc := normal_cusp_lift_coordinates F 1 ε (Or.inl rfl) hε hDeck (upperPoint x y)
  have hCoord : F (upperPoint x y) = upperPoint (ε*x+a) y := by
    apply UpperHalfPlane.ext_re_im
    · simpa [upperPoint,a] using hc.2
    · simpa [upperPoint] using hc.1
  change OrbitSurface.projection Γ (D.scaling j • upperPoint (ε*x+a) y) =
    OrbitSurface.projection Γ (C.scaling i • upperPoint x y)
  rw [← hCoord,hF,smul_inv_smul]
  exact OrbitSurface.projection_smul Γ g (C.scaling i • upperPoint x y)

private theorem integral_periodAffine (f : ℝ → ℂ) (hPer : Function.Periodic f 1)
    (ε a : ℝ) (hε : ε = 1 ∨ ε = -1) :
    (∫ x, f (ε*x+a) ∂horocycleMeasure) = ∫ x, f x ∂horocycleMeasure := by
  unfold horocycleMeasure
  simp only [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le zero_le_one]
  rcases hε with rfl | rfl
  · simp only [one_mul,intervalIntegral.integral_comp_add_right,zero_add]
    simpa [add_comm 1 a] using hPer.intervalIntegral_add_eq a 0
  · have hSub : (fun x : ℝ => f ((-1 : ℝ)*x+a)) = fun x => f (a-x) := by
      funext x
      congr 1
      ring
    rw [hSub,intervalIntegral.integral_comp_sub_left,sub_zero]
    simpa only [sub_add_cancel,zero_add] using hPer.intervalIntegral_add_eq (a-1) 0

/-- All-height constant terms agree for the same primitive cusp, with
literal width-one horocycle measure in both original atlases. -/
theorem actual_cusp_average_of_same_cuspClass (i : Fin C.count) (j : Fin D.count)
    (h : cuspClass Γ C i = cuspClass Γ D j) (f : ActualPDE.Surface Γ → ℂ) (y : ℝ) :
    (∫ x, pullback C f i x y ∂horocycleMeasure) = ∫ x, pullback D f j x y ∂horocycleMeasure := by
  obtain ⟨ε,a,hε,hCoord⟩ := actual_horocyclePoint_of_same_cuspClass C D i j h
  have hPer : Function.Periodic (fun x => pullback D f j x y) 1 := by
    intro x
    unfold pullback
    split_ifs with hy
    · exact congrArg f (D.periodOne j x ⟨y,hy⟩)
    · rfl
  rw [← integral_periodAffine _ hPer ε a hε]
  congr 1
  funext x
  unfold pullback
  split_ifs with hy
  · rw [hCoord x ⟨y,hy⟩]
  · rfl

/-- The original cuspidal L² space is intrinsic to the same surface.
Both atlases enumerate all primitive actual cusp classes. -/
theorem actual_atlasIndependence (C D : CuspAtlas Γ) : AtlasIndependenceTarget C D := by
  have hClasses (C D : CuspAtlas Γ) : cuspClasses C ⊆ cuspClasses D := by
    intro u hu
    obtain ⟨f,hf,hu,hfZero⟩ := hu
    refine ⟨f,hf,hu,(actual_cusp_fubini_representatives D).1 f hf,fun j => ?_⟩
    obtain ⟨i,hi⟩ := cuspClass_surjective Γ C (cuspClass Γ D j)
    filter_upwards [hfZero.2 i] with y hy
    rw [← actual_cusp_average_of_same_cuspClass C D i j hi f y]
    exact hy
  have heq : cuspClasses C = cuspClasses D := Subset.antisymm (hClasses C D) (hClasses D C)
  unfold AtlasIndependenceTarget cuspidalSubspace
  rw [heq]

/-- The actual low-energy counts with multiplicity are independent of the
complete width-one atlas on the common Laplacian. -/
theorem actual_lowMeasures_atlasIndependence
    (hG : PartialSpectral.GraphSingleValued (ActualOperator.closedDifferentialGraph Γ)) :
    cuspidalLowMeasure C hG = cuspidalLowMeasure D hG ∧
      residualLowMeasure C hG = residualLowMeasure D hG := by
  have h : cuspidalSubspace C = cuspidalSubspace D := actual_atlasIndependence C D
  constructor
  · simp only [cuspidalLowMeasure, cuspidalEigenspace, h]
  · simp only [residualLowMeasure, residualEigenspace, h]

/-- The original cusp tail charts embed simultaneously from any common
height `Y ≥ 1`, for example the length-one height and height two. -/
theorem actual_atlas_standard_tails (Y : ℝ) (hY : 1 ≤ Y) :
    let hPos : 0 < Y := zero_lt_one.trans_le hY
    (∀ j, Function.Injective (tailMap Γ (C.scaling j) Y hPos)) ∧
      ∀ i j, i ≠ j → Disjoint (range (tailMap Γ (C.scaling i) Y hPos))
        (range (tailMap Γ (C.scaling j) Y hPos)) := by
  let hPos : 0 < Y := zero_lt_one.trans_le hY
  change (∀ j, Function.Injective (tailMap Γ (C.scaling j) Y hPos)) ∧
    ∀ i j, i ≠ j → Disjoint (range (tailMap Γ (C.scaling i) Y hPos))
      (range (tailMap Γ (C.scaling j) Y hPos))
  let z (p : Cylinder Y) : ℍ := upperPoint p.val.1 ⟨p.val.2,hPos.trans p.property.2⟩
  let U (j : Fin C.count) := (fun w : ℍ => C.scaling j • w) '' horoballStrip 1 1
  have hUnit (j : Fin C.count) (p : Cylinder Y) : C.scaling j • z p ∈ U j := by
    refine ⟨z p,?_,rfl⟩
    change (z p).re ∈ Ico 0 1 ∧ 1 < (z p).im
    simpa [z,upperPoint] using And.intro p.property.1 (hY.trans_lt p.property.2)
  have hSub (j : Fin C.count) :
      range (tailMap Γ (C.scaling j) Y hPos) ⊆ OrbitSurface.projection Γ '' U j := by
    rintro _ ⟨p,rfl⟩
    exact ⟨C.scaling j • z p,hUnit j p,rfl⟩
  constructor
  · intro j p q h
    change OrbitSurface.projection Γ (C.scaling j • z p) =
      OrbitSurface.projection Γ (C.scaling j • z q) at h
    have hLift := actual_unit_cusp_period_injective Γ (C.scaling j) (C.generator j)
      (generator_primitive Γ C j) (generator_inFrame Γ C j) (hUnit j p) (hUnit j q) h
    have hPoint := (isometry_smul ℍ (C.scaling j)).injective hLift
    apply Subtype.ext
    apply Prod.ext
    · simpa [z,upperPoint] using congrArg UpperHalfPlane.re hPoint
    · simpa [z,upperPoint] using congrArg UpperHalfPlane.im hPoint
  · intro i j hij
    have hDifferent : ¬ ∃ g : Γ, C.generator j = g * C.generator i * g⁻¹ ∨
        C.generator j = g * (C.generator i)⁻¹ * g⁻¹ := by
      intro he
      apply hij
      apply cuspClass_injective Γ C
      exact (parabolicCuspClass_eq_iff Γ
        ⟨C.generator i,generator_primitive Γ C i⟩
        ⟨C.generator j,generator_primitive Γ C j⟩).mpr he
    exact (actual_distinct_unit_cusp_disjoint Γ (C.scaling i) (C.scaling j)
      (C.generator i) (C.generator j) (generator_primitive Γ C i) (generator_primitive Γ C j)
      (generator_inFrame Γ C i) (generator_inFrame Γ C j) hDifferent).mono (hSub i) (hSub j)

end WP.V5.Task2.CriticalMoving.Cusps
