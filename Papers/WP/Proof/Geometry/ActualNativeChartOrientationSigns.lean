import Papers.WP.Proof.Geometry.ActualCuspAmbientCoordinates
import Mathlib.LinearAlgebra.Basis.Fin
import Mathlib.LinearAlgebra.Determinant
import Mathlib.Analysis.Calculus.FDeriv.Prod

noncomputable section
open scoped UpperHalfPlane MatrixGroups Topology Manifold ContDiff
open Set Metric Topology
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicMargulis
open WP.Geometry.HyperbolicModel.Axial.AxisClassification

namespace WP.Geometry.HyperbolicCusps

/-- The original signed-to-absolute period chart change can reverse orientation. -/
def cuspOrientationSign (q : ℝ) : ℝ := q / |q|

theorem cuspOrientationSign_sq (q : ℝ) (hq : q ≠ 0) : cuspOrientationSign q ^ 2 = 1 := by
  simp [cuspOrientationSign, div_pow, sq_abs, hq]

theorem cuspOrientationSign_neg (q : ℝ) (hq : q < 0) : cuspOrientationSign q = -1 := by
  simp [cuspOrientationSign, abs_of_neg hq, hq.ne]

/-- Named angular reflection of the real model; the original atlas is not modified. -/
def cuspHalfPlaneReorientation (q : ℝ) (hq : q ≠ 0) :
    EuclideanHalfSpace 2 ≃ₜ EuclideanHalfSpace 2 where
  toFun v := ⟨WithLp.toLp 2 ![v.val 0, cuspOrientationSign q * v.val 1], v.property⟩
  invFun v := ⟨WithLp.toLp 2 ![v.val 0, cuspOrientationSign q * v.val 1], v.property⟩
  left_inv v := by
    apply Subtype.ext
    apply (WithLp.equiv 2 (Fin 2 → ℝ)).injective
    funext i
    fin_cases i
    · rfl
    · change cuspOrientationSign q * (cuspOrientationSign q * v.val 1) = v.val 1
      rw [← mul_assoc, ← sq, cuspOrientationSign_sq q hq, one_mul]
  right_inv v := by
    apply Subtype.ext
    apply (WithLp.equiv 2 (Fin 2 → ℝ)).injective
    funext i
    fin_cases i
    · rfl
    · change cuspOrientationSign q * (cuspOrientationSign q * v.val 1) = v.val 1
      rw [← mul_assoc, ← sq, cuspOrientationSign_sq q hq, one_mul]
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

@[simp] theorem cuspHalfPlaneReorientation_normal (q : ℝ) (hq : q ≠ 0)
    (v : EuclideanHalfSpace 2) : (cuspHalfPlaneReorientation q hq v).val 0 = v.val 0 := rfl

/-- Off-diagonal derivative in the actual normal-first/physical-horizontal coordinates. -/
def cuspCrossDerivative (a b : ℝ) : (ℝ × ℝ) →L[ℝ] ℝ × ℝ :=
  (a • ContinuousLinearMap.snd ℝ ℝ ℝ).prod (b • ContinuousLinearMap.fst ℝ ℝ ℝ)

theorem cuspCrossDerivative_det (a b : ℝ) : (cuspCrossDerivative a b).det = -a * b := by
  have hm : LinearMap.toMatrix (Module.Basis.finTwoProd ℝ) (Module.Basis.finTwoProd ℝ)
      (cuspCrossDerivative a b).toLinearMap = !![0, a; b, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [LinearMap.toMatrix_apply, cuspCrossDerivative]
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix (Module.Basis.finTwoProd ℝ), hm]
  simp [Matrix.det_fin_two]

/-- Real-plane forward formula of the original absolute-period angular chart. -/
def oldCuspLogPlane (q ell : ℝ) (w : ℝ × ℝ) : ℝ × ℝ :=
  (ell - Real.log w.2, cuspOrientationSign q * w.1)

theorem oldCuspLogPlane_hasFDerivAt (q ell : ℝ) (w : ℝ × ℝ) (hy : w.2 ≠ 0) :
    HasFDerivAt (oldCuspLogPlane q ell) (cuspCrossDerivative (-w.2⁻¹)
      (cuspOrientationSign q)) w := by
  have hylog := (Real.hasDerivAt_log hy).comp_hasFDerivAt w (hasFDerivAt_snd (𝕜 := ℝ) (p := w))
  have hx := (hasFDerivAt_fst (𝕜 := ℝ) (p := w)).const_mul (cuspOrientationSign q)
  convert! ((hasFDerivAt_const ell w).sub hylog).prodMk hx using 1
  ext
  all_goals
    norm_num [cuspCrossDerivative, ContinuousLinearMap.comp, ContinuousLinearMap.prod,
      ContinuousLinearMap.inl, ContinuousLinearMap.inr]

theorem oldCuspLogPlane_det (q ell : ℝ) (w : ℝ × ℝ) (hy : 0 < w.2) :
    (fderiv ℝ (oldCuspLogPlane q ell) w).det = cuspOrientationSign q / w.2 := by
  rw [(oldCuspLogPlane_hasFDerivAt q ell w hy.ne').fderiv, cuspCrossDerivative_det]
  ring

/-- The physical-angular chart has positive real derivative, with no sign premise on q. -/
def positiveCuspLogPlane (ell : ℝ) (w : ℝ × ℝ) : ℝ × ℝ := (ell - Real.log w.2, w.1)

theorem positiveCuspLogPlane_hasFDerivAt (ell : ℝ) (w : ℝ × ℝ) (hy : w.2 ≠ 0) :
    HasFDerivAt (positiveCuspLogPlane ell) (cuspCrossDerivative (-w.2⁻¹) 1) w := by
  have hylog := (Real.hasDerivAt_log hy).comp_hasFDerivAt w (hasFDerivAt_snd (𝕜 := ℝ) (p := w))
  convert! ((hasFDerivAt_const ell w).sub hylog).prodMk
    (hasFDerivAt_fst (𝕜 := ℝ) (p := w)) using 1
  ext
  all_goals
    norm_num [cuspCrossDerivative, ContinuousLinearMap.comp, ContinuousLinearMap.prod,
      ContinuousLinearMap.inl, ContinuousLinearMap.inr]

theorem positiveCuspLogPlane_det (ell : ℝ) (w : ℝ × ℝ) (hy : 0 < w.2) :
    (fderiv ℝ (positiveCuspLogPlane ell) w).det = w.2⁻¹ := by
  rw [(positiveCuspLogPlane_hasFDerivAt ell w hy.ne').fderiv, cuspCrossDerivative_det]
  ring

theorem positiveCuspLogPlane_det_pos (ell : ℝ) (w : ℝ × ℝ) (hy : 0 < w.2) :
    0 < (fderiv ℝ (positiveCuspLogPlane ell) w).det := by
  rw [positiveCuspLogPlane_det ell w hy]
  exact inv_pos.mpr hy

end WP.Geometry.HyperbolicCusps

namespace WP.Geometry.HyperbolicCusps

/-- The negative-period chart really reverses orientation before correction. -/
theorem oldCuspLogPlane_det_neg (q ell : ℝ) (hq : q < 0) (w : ℝ × ℝ) (hy : 0 < w.2) :
    (fderiv ℝ (oldCuspLogPlane q ell) w).det < 0 := by
  rw [oldCuspLogPlane_det q ell w hy, cuspOrientationSign_neg q hq]
  exact div_neg_of_neg_of_pos (by norm_num) hy

/-- The actual inverse plane-coordinate formula, before its original SL₂ frame. -/
def cuspPlaneLift (ell : ℝ) (v : ℝ × ℝ) : ℝ × ℝ :=
  Complex.equivRealProdCLM (ambientCuspUpper ell v)

theorem cuspPlaneLift_hasFDerivAt (ell : ℝ) (v : ℝ × ℝ) :
    HasFDerivAt (cuspPlaneLift ell) (cuspCrossDerivative 1 (-Real.exp (ell - v.1))) v := by
  have he := (Real.hasDerivAt_exp (ell - v.1)).comp_hasFDerivAt v
    ((hasFDerivAt_const ell v).sub (hasFDerivAt_fst (𝕜 := ℝ) (p := v)))
  convert! (hasFDerivAt_snd (𝕜 := ℝ) (p := v)).prodMk he using 1
  ext
  all_goals
    norm_num [cuspPlaneLift, ambientCuspUpper, cuspCrossDerivative, ContinuousLinearMap.comp,
      ContinuousLinearMap.prod, ContinuousLinearMap.inl, ContinuousLinearMap.inr]

theorem cuspPlaneLift_det (ell : ℝ) (v : ℝ × ℝ) :
    (fderiv ℝ (cuspPlaneLift ell) v).det = Real.exp (ell - v.1) := by
  rw [(cuspPlaneLift_hasFDerivAt ell v).fderiv, cuspCrossDerivative_det]
  ring

/-- The actual frame Jacobian is strictly positive, by Mathlib's proved Möbius formula. -/
theorem actualSLFrameJacobian_pos (P : SL(2, ℝ)) (z : ℍ) :
    0 < (UpperHalfPlane.smulFDeriv (Matrix.SpecialLinearGroup.mapGL ℝ P) z).det := by
  rw [UpperHalfPlane.det_smulFDeriv]
  have hd := norm_pos_iff.mpr
    (UpperHalfPlane.denom_ne_zero (Matrix.SpecialLinearGroup.mapGL ℝ P) z)
  simp [hd]

/-- This named chart corrects only the angular sign of the old actual chart. -/
def actualPositiveCoreCollarHalfPlaneChart (Γ : Subgroup SL(2, ℝ))
    [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] (γ : Γ) (hγ : γ ∈ primitiveParabolics Γ)
    (P : SL(2, ℝ)) (q : ℝ)
    (hform : inFrame P γ = unipotent q ∨ inFrame P γ = -unipotent q) (hq : q ≠ 0)
    (δ : ℝ) (hδ : 0 < δ) (hsmall : δ < 1 / 4) (a : ℝ) :=
  (actualCoreCollarHalfPlaneChart Γ γ hγ P q hform hq δ hδ hsmall a).transHomeomorph
    (cuspHalfPlaneReorientation q hq)

@[simp] theorem actualPositiveCoreCollarHalfPlaneChart_source
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (γ : Γ) (hγ : γ ∈ primitiveParabolics Γ) (P : SL(2, ℝ)) (q : ℝ)
    (hform : inFrame P γ = unipotent q ∨ inFrame P γ = -unipotent q) (hq : q ≠ 0)
    (δ : ℝ) (hδ : 0 < δ) (hsmall : δ < 1 / 4) (a : ℝ) :
    (actualPositiveCoreCollarHalfPlaneChart Γ γ hγ P q hform hq δ hδ hsmall a).source =
      (actualCoreCollarHalfPlaneChart Γ γ hγ P q hform hq δ hδ hsmall a).source := rfl

theorem actualPositiveCoreCollarHalfPlaneChart_zero_iff
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (hf : OrbitSurface.area Γ univ ≠ ⊤)
    (γ : Γ) (hγ : γ ∈ primitiveParabolics Γ) (P : SL(2, ℝ)) (q : ℝ)
    (hform : inFrame P γ = unipotent q ∨ inFrame P γ = -unipotent q) (hq : q ≠ 0)
    (δ : ℝ) (hδ : 0 < δ) (hsmall : δ < 1 / 4) (a : ℝ) (p : deepParabolicTruncation Γ δ)
    (hp : p ∈ (actualPositiveCoreCollarHalfPlaneChart Γ γ hγ P q hform hq δ hδ hsmall a).source) :
    (actualPositiveCoreCollarHalfPlaneChart Γ γ hγ P q hform hq δ hδ hsmall a p).val 0 = 0 ↔
      p.val ∈ frontier (deepParabolicTruncation Γ δ) :=
  actualCoreCollarHalfPlaneChart_zero_iff Γ hf γ hγ P q hform hq δ hδ hsmall a p hp

end WP.Geometry.HyperbolicCusps

namespace WP.Geometry.HyperbolicCusps

theorem cuspOrientationSign_corrects_log (q ell : ℝ) (hq : q ≠ 0) (w : ℝ × ℝ) :
    ((oldCuspLogPlane q ell w).1,
      cuspOrientationSign q * (oldCuspLogPlane q ell w).2) = positiveCuspLogPlane ell w := by
  apply Prod.ext
  · rfl
  change cuspOrientationSign q * (cuspOrientationSign q * w.1) = w.1
  rw [← mul_assoc, ← sq, cuspOrientationSign_sq q hq, one_mul]

/-- The original rescaling of a lifted real coordinate retains its signed period. -/
theorem actualCuspAbsPeriodHomeomorph_signed (q : ℝ) (hq : q ≠ 0) (x : ℝ) :
    actualCuspAbsPeriodHomeomorph q hq (x : AddCircle |q|) =
      (cuspOrientationSign q * x : ℝ) := by
  change AddCircle.homeomorphAddCircle |q| q (abs_ne_zero.mpr hq) hq _ = _
  rw [AddCircle.homeomorphAddCircle_apply_mk]
  congr 1
  simp only [cuspOrientationSign, div_eq_mul_inv]
  ring

/-- On an actual angle window, the old angular coordinate is exactly the signed lift. -/
theorem actualCuspAngularChart_signed_lift (q : ℝ) (hq : q ≠ 0) (a x : ℝ)
    (hx : cuspOrientationSign q * x ∈ Ioo a (a + |q|)) :
    actualCuspAngularChart q hq a (x : AddCircle q) = cuspOrientationSign q * x := by
  let : Fact (0 < |q|) := ⟨abs_pos.mpr hq⟩
  let E := actualCuspAbsPeriodHomeomorph q hq
  have hE : E ((cuspOrientationSign q * x : ℝ) : AddCircle |q|) = (x : AddCircle q) := by
    rw [actualCuspAbsPeriodHomeomorph_signed]
    congr 1
    rw [← mul_assoc, ← sq, cuspOrientationSign_sq q hq, one_mul]
  unfold actualCuspAngularChart
  rw [OpenPartialHomeomorph.coe_trans]
  change (AddCircle.openPartialHomeomorphCoe |q| a).symm (E.symm _) = _
  rw [← hE, E.symm_apply_apply]
  exact (AddCircle.openPartialHomeomorphCoe |q| a).left_inv hx

theorem actualCuspAngularChart_signed_mem_source (q : ℝ) (hq : q ≠ 0) (a x : ℝ)
    (hx : cuspOrientationSign q * x ∈ Ioo a (a + |q|)) :
    (x : AddCircle q) ∈ (actualCuspAngularChart q hq a).source := by
  let : Fact (0 < |q|) := ⟨abs_pos.mpr hq⟩
  let E := actualCuspAbsPeriodHomeomorph q hq
  have hE : E ((cuspOrientationSign q * x : ℝ) : AddCircle |q|) = (x : AddCircle q) := by
    rw [actualCuspAbsPeriodHomeomorph_signed]
    congr 1
    rw [← mul_assoc, ← sq, cuspOrientationSign_sq q hq, one_mul]
  refine ⟨mem_univ _, ?_⟩
  change E.symm (x : AddCircle q) ∈ (AddCircle.openPartialHomeomorphCoe |q| a).target
  rw [← hE, E.symm_apply_apply]
  exact (AddCircle.openPartialHomeomorphCoe |q| a).map_source hx

end WP.Geometry.HyperbolicCusps

namespace WP.Geometry.HyperbolicCusps

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (γ : Γ) (hγ : γ ∈ primitiveParabolics Γ) (P : SL(2, ℝ)) (q : ℝ)
    (hform : inFrame P γ = unipotent q ∨ inFrame P γ = -unipotent q) (hq : q ≠ 0)
    (δ : ℝ) (hδ : 0 < δ) (hsmall : δ < 1 / 4) (a t x : ℝ)
    (ht : t ∈ Ico (0 : ℝ) (actualInwardCuspWidth q δ))
    (hx : cuspOrientationSign q * x ∈ Ioo a (a + |q|))

include hx

/-- The actual reoriented chart is defined at this original signed-frame point. -/
theorem actualPositiveCoreCollarHalfPlaneChart_mem_source :
    actualCoreInwardCuspCollar Γ γ hγ P q hform hq δ hδ hsmall
      ((x : AddCircle q), ⟨t, ht⟩) ∈
        (actualPositiveCoreCollarHalfPlaneChart Γ γ hγ P q hform hq δ hδ hsmall a).source := by
  refine ⟨((x : AddCircle q), ⟨t, ht⟩), ?_, rfl⟩
  exact ⟨actualCuspAngularChart_signed_mem_source q hq a x hx, mem_univ _⟩

/-- Both coordinates, including the physical signed angular coordinate, are identified. -/
theorem actualPositiveCoreCollarHalfPlaneChart_apply_frame :
    actualPositiveCoreCollarHalfPlaneChart Γ γ hγ P q hform hq δ hδ hsmall a
      (actualCoreInwardCuspCollar Γ γ hγ P q hform hq δ hδ hsmall
        ((x : AddCircle q), ⟨t, ht⟩)) =
          (⟨WithLp.toLp 2 ![t, x], ht.1⟩ : EuclideanHalfSpace 2) := by
  apply Subtype.ext
  apply (WithLp.equiv 2 (Fin 2 → ℝ)).injective
  funext i
  fin_cases i
  · exact actualCoreCollarHalfPlaneChart_normal Γ γ hγ P q hform hq δ hδ hsmall a _
  · change cuspOrientationSign q *
      (actualCoreCollarHalfPlaneChart Γ γ hγ P q hform hq δ hδ hsmall a
        (actualCoreInwardCuspCollar Γ γ hγ P q hform hq δ hδ hsmall
          ((x : AddCircle q), ⟨t, ht⟩))).val 1 = x
    rw [actualCoreCollarHalfPlaneChart, OpenPartialHomeomorph.lift_openEmbedding_apply]
    change cuspOrientationSign q * actualCuspAngularChart q hq a (x : AddCircle q) = x
    rw [actualCuspAngularChart_signed_lift q hq a x hx,
      ← mul_assoc, ← sq, cuspOrientationSign_sq q hq, one_mul]

/-- The original πΓ(P·(x+i exp(ell−t))) is the actual inverse, not a proposed model. -/
theorem actualPositiveCoreCollarHalfPlaneChart_inverse_frame :
    ((actualPositiveCoreCollarHalfPlaneChart Γ γ hγ P q hform hq δ hδ hsmall a).symm
      (⟨WithLp.toLp 2 ![t, x], ht.1⟩ : EuclideanHalfSpace 2)).val =
        actualAmbientCuspMap Γ P (cuspCutHeight q δ) (t, x) := by
  have hs := actualPositiveCoreCollarHalfPlaneChart_mem_source Γ γ hγ P q hform hq
    δ hδ hsmall a t x ht hx
  have hi := (actualPositiveCoreCollarHalfPlaneChart Γ γ hγ P q hform hq
    δ hδ hsmall a).left_inv hs
  rw [actualPositiveCoreCollarHalfPlaneChart_apply_frame Γ γ hγ P q hform hq
    δ hδ hsmall a t x ht hx] at hi
  rw [hi]
  exact (actualAmbientCuspMap_eq_coreCollar Γ γ hγ P q hform hq δ hδ hsmall t x ht).symm

end WP.Geometry.HyperbolicCusps

namespace WP.Geometry.HyperbolicCusps

/-- Normal/physical-horizontal coordinates, without extending the half-space inverse. -/
def nativeHalfPlanePair (v : EuclideanHalfSpace 2) : ℝ × ℝ := (v.val 0, v.val 1)

theorem actualCuspAngularChart_value_mem (q : ℝ) (hq : q ≠ 0) (a : ℝ)
    (y : AddCircle q) (hy : y ∈ (actualCuspAngularChart q hq a).source) :
    actualCuspAngularChart q hq a y ∈ Ioo a (a + |q|) := by
  have hh := (actualCuspAngularChart q hq a).map_source hy
  exact hh.1

theorem actualCuspAngularChart_physical_lift (q : ℝ) (hq : q ≠ 0) (a : ℝ)
    (y : AddCircle q) (hy : y ∈ (actualCuspAngularChart q hq a).source) :
    ((cuspOrientationSign q * actualCuspAngularChart q hq a y : ℝ) : AddCircle q) = y := by
  let : Fact (0 < |q|) := ⟨abs_pos.mpr hq⟩
  have hh := (actualCuspAngularChart q hq a).left_inv hy
  change actualCuspAbsPeriodHomeomorph q hq
    ((AddCircle.openPartialHomeomorphCoe |q| a)
      (actualCuspAngularChart q hq a y)) = y at hh
  change actualCuspAbsPeriodHomeomorph q hq
    ((actualCuspAngularChart q hq a y : ℝ) : AddCircle |q|) = y at hh
  rw [actualCuspAbsPeriodHomeomorph_signed] at hh
  exact hh

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (γ : Γ) (hγ : γ ∈ primitiveParabolics Γ) (P : SL(2, ℝ)) (q : ℝ)
    (hform : inFrame P γ = unipotent q ∨ inFrame P γ = -unipotent q) (hq : q ≠ 0)
    (δ : ℝ) (hδ : 0 < δ) (hsmall : δ < 1 / 4) (a : ℝ)

/-- Every point in the actual chart source has the proved physical lift, including its window. -/
theorem actualPositiveCoreCollarHalfPlaneChart_source_lift
    (r : deepParabolicTruncation Γ δ)
    (hr : r ∈ (actualPositiveCoreCollarHalfPlaneChart Γ γ hγ P q hform hq
      δ hδ hsmall a).source) :
    ∃ (t x : ℝ) (ht : t ∈ Ico (0 : ℝ) (actualInwardCuspWidth q δ)),
      cuspOrientationSign q * x ∈ Ioo a (a + |q|) ∧
      r = actualCoreInwardCuspCollar Γ γ hγ P q hform hq δ hδ hsmall
        ((x : AddCircle q), ⟨t, ht⟩) := by
  obtain ⟨p, hp, rfl⟩ := hr
  let u := actualCuspAngularChart q hq a p.1
  let x := cuspOrientationSign q * u
  have hx : cuspOrientationSign q * x ∈ Ioo a (a + |q|) := by
    dsimp [x]
    rw [← mul_assoc, ← sq, cuspOrientationSign_sq q hq, one_mul]
    exact actualCuspAngularChart_value_mem q hq a p.1 hp.1
  refine ⟨p.2.val, x, p.2.property, hx, ?_⟩
  have hp1 : (x : AddCircle q) = p.1 :=
    actualCuspAngularChart_physical_lift q hq a p.1 hp.1
  rw [hp1]

/-- The inverse identity is proved for every point of the original actual target. -/
theorem actualPositiveCoreCollarHalfPlaneChart_inverse_all
    (v : EuclideanHalfSpace 2)
    (hv : v ∈ (actualPositiveCoreCollarHalfPlaneChart Γ γ hγ P q hform hq
      δ hδ hsmall a).target) :
    ((actualPositiveCoreCollarHalfPlaneChart Γ γ hγ P q hform hq
      δ hδ hsmall a).symm v).val =
        actualAmbientCuspMap Γ P (cuspCutHeight q δ) (nativeHalfPlanePair v) := by
  let e := actualPositiveCoreCollarHalfPlaneChart Γ γ hγ P q hform hq δ hδ hsmall a
  obtain ⟨t, x, ht, hx, heq⟩ := actualPositiveCoreCollarHalfPlaneChart_source_lift
    Γ γ hγ P q hform hq δ hδ hsmall a (e.symm v) (e.map_target hv)
  have he := congrArg e heq
  rw [e.right_inv hv, actualPositiveCoreCollarHalfPlaneChart_apply_frame
    Γ γ hγ P q hform hq δ hδ hsmall a t x ht hx] at he
  rw [he]
  exact actualPositiveCoreCollarHalfPlaneChart_inverse_frame
    Γ γ hγ P q hform hq δ hδ hsmall a t x ht hx

end WP.Geometry.HyperbolicCusps
