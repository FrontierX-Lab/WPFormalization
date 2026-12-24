import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualFiniteOriginPeriod
import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualFiniteOriginPrimitive
import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualFiniteRootLabelledCusps
import Papers.WP.Proof.Geometry.DiscreteDiagonalStabilizer

/-! The exact primitive origin period gives the width-one frame used by
the original labelled cusp atlas, at the physical origin-decoration height. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped MatrixGroups UpperHalfPlane

namespace WP.V5.Brownian.BC.FiniteForestGeometry

open Common SideDevelopment OpeningHead OriginLevelDictionary
open WP.V5.Brownian.BC.Geometry WP.V5.Brownian.BC.InfiniteAreaClassLaw
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.V5.Local.BorderedWP.TraceCoordinates (sl_mk_eq_sign)
open WP.V5.Local.ConformalWitness.CuspDiskFamily (isParabolicPSL_conjugate_iff)
open WP.V5.Stage1.CoherentLift
open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicMargulis WP.Geometry.HyperbolicCollar
open WP.Geometry.HyperbolicModel.Axial WP.Geometry.HyperbolicModel.Axial.AxisClassification
open WP.Geometry.HyperbolicModel.Axial.Classification

variable (t : StrictFiniteTree 0) [Fintype (Vertex (.inl t.val))]

def finiteOriginRawRootFrameSL : SL(2, ℝ) :=
  sideFrameSL 0 * diagonal (Real.log (cubicOriginHeight
    (vertexLambdas (.inl t.val) (rootVertex (.inl t.val))) 0))

def finiteOriginUnitRootFrameSL : SL(2, ℝ) :=
  finiteOriginRawRootFrameSL t * diagonal (Real.log (finiteOriginScale t.val))

omit [Fintype (Vertex (.inl t.val))] in
theorem finite_origin_raw_root_frame_projects (D : DevelopingAtlas (.inl t.val)) :
    (QuotientGroup.mk (finiteOriginRawRootFrameSL t) : PSL2) =
      finiteRawOriginCornerFrame D (rootVertex (.inl t.val)) 0 := by
  rw [finiteOriginRawRootFrameSL,QuotientGroup.mk_mul,finiteRawOriginCornerFrame,
    D.root_chart,one_mul,rawOriginCornerFrame,cubicOriginFrame_eq_sideFrame,sideFrame]

private theorem finite_origin_unit_frame_first_entry :
    finiteOriginUnitRootFrameSL t 0 0 = 0 := by
  unfold finiteOriginUnitRootFrameSL finiteOriginRawRootFrameSL
  change ((sideFrameSL 0).val * (diagonal _).val * (diagonal _).val) 0 0 = 0
  simp [sideFrameSL,Matrix.mul_apply,Fin.sum_univ_two,diagonal_val]

private theorem inFrame_lower_entry_zero_of_left (P A : SL(2, ℝ))
    (hP : P 0 0 = 0) (hA : A 0 1 = 0) : inFrame P A 1 0 = 0 := by
  change (Matrix.adjugate P.val * A.val * P.val) 1 0 = 0
  simp [Matrix.adjugate_fin_two,Matrix.mul_apply,Fin.sum_univ_two,Matrix.vecMul,dotProduct,hP,hA]

private theorem actual_finite_origin_unit_frame_positive
    (D : DevelopingAtlas (.inl t.val)) (w : FreeGroup (OpeningFoldIndex t.val))
    (hW : (finiteRawOriginCornerFrame D (rootVertex (.inl t.val)) 0)⁻¹ *
        openingFoldHom D 0 w * finiteRawOriginCornerFrame D (rootVertex (.inl t.val)) 0 =
      originHorizontalTranslation (-finiteOriginScale t.val)) :
    (QuotientGroup.mk (finiteOriginUnitRootFrameSL t) : PSL2)⁻¹ *
      (openingFoldHom D 0 w)⁻¹ * (QuotientGroup.mk (finiteOriginUnitRootFrameSL t) : PSL2) =
        originHorizontalTranslation 1 := by
  let F := finiteRawOriginCornerFrame D (rootVertex (.inl t.val)) 0
  let S := finiteOriginScale t.val
  let M := diagonal (Real.log S)
  let m : PSL2 := QuotientGroup.mk M
  have hS : 0 < S := actual_finiteOriginScale_positive t
  have hP : (QuotientGroup.mk (finiteOriginUnitRootFrameSL t) : PSL2) = F*m := by
    rw [finiteOriginUnitRootFrameSL,QuotientGroup.mk_mul,finite_origin_raw_root_frame_projects]
  change F⁻¹ * openingFoldHom D 0 w * F = originHorizontalTranslation (-S) at hW
  have hPos : F⁻¹ * (openingFoldHom D 0 w)⁻¹ * F = originHorizontalTranslation S := by
    rw [←neg_neg S,originHorizontalTranslation_neg,←hW]
    group
  have h1 : M⁻¹ * unipotent S * M = unipotent 1 := by
    rw [diagonal_inverse_conjugate_unipotent]
    congr 1
    have he : Real.exp (Real.log S / 2) ^ 2 = S := by
      rw [pow_two,←Real.exp_add,show Real.log S / 2 + Real.log S / 2 = Real.log S by ring,
        Real.exp_log hS]
    rw [inv_pow,he,inv_mul_cancel₀ hS.ne']
  rw [hP,show (F * m)⁻¹ * (openingFoldHom D 0 w)⁻¹ * (F * m) =
    m⁻¹ * (F⁻¹ * (openingFoldHom D 0 w)⁻¹ * F) * m by group,hPos]
  simpa only [m,originHorizontalTranslation,QuotientGroup.mk_inv,QuotientGroup.mk_mul] using
    congrArg (fun A : SL(2,ℝ) => (QuotientGroup.mk A : PSL2)) h1

theorem exists_actual_finite_unit_origin_labelled_cusps
    (D : DevelopingRealization (.inl t.val)) :
    ∃ C : LabelledCuspGeometry (actualGroup D.atlas D.holonomy) (t.val.1.numLeaves + 2),
      (∀ j : Fin (t.val.1.numLeaves + 1), (C.peripheral.generator j.castSucc : PSL2) =
        foldGenerator D.atlas (actualFiniteRootLeafLabels t.val j).val) ∧
      C.atlas.scaling (C.labels (Fin.last (t.val.1.numLeaves + 1))) =
        finiteOriginUnitRootFrameSL t := by
  let Γ := actualGroup D.atlas D.holonomy
  let l := finiteAtlasLift D.atlas D.holonomy
  let : DiscreteTopology l.group := lift_discrete (Deck Γ) l
  let : IsCancelSMul (Deck Γ) ℍ := native_free_of_torsionFree (Deck Γ) Γ.property.2
  let : IsCancelSMul l.group ℍ := lift_free (Deck Γ) l
  let P := finiteOriginUnitRootFrameSL t
  obtain ⟨w,hχ,hW⟩ := actual_finite_origin_exact_period t D.atlas
  let E := finiteOriginFoldWords D
  let z := E w
  let x := l.equivalence.symm z
  let q := x⁻¹
  let χ := (openingTargetExponent t.val).comp E.symm.toMonoidHom
  have hχ' : Multiplicative.toAdd (χ z) = 1 := by simpa [χ,z] using hχ
  have hPrim := origin_factor_primitive D z χ hχ'
  have hx : x ≠ 1 := by
    intro h
    apply hPrim.1
    simpa only [x,MulEquiv.apply_symm_apply,map_one] using congrArg l.equivalence h
  have hxPow (a : l.group) (n : ℕ) (hn : 2 ≤ n) : a ^ n ≠ x := by
    intro h
    apply hPrim.2 (l.equivalence a) n hn
    simpa only [x,map_pow,MulEquiv.apply_symm_apply] using congrArg l.equivalence h
  have hq : q ≠ 1 := inv_ne_one.mpr hx
  have hqPow : ∀ (a : l.group) (n : ℕ), 2 ≤ n → a ^ n ≠ q := primitive_inverse x hxPow
  have hQ : (QuotientGroup.mk (inFrame P q.val) : PSL2) = originHorizontalTranslation 1 := by
    unfold inFrame
    rw [QuotientGroup.mk_mul,QuotientGroup.mk_mul,QuotientGroup.mk_inv,l.projects]
    change _ * (l.equivalence x⁻¹ : PSL2) * _ = _
    rw [map_inv,Subgroup.coe_inv,show l.equivalence x = z from l.equivalence.apply_symm_apply z]
    rw [show (z : PSL2) = openingFoldHom D.atlas 0 w from finiteOriginFoldWords_coe D w]
    exact actual_finite_origin_unit_frame_positive t D.atlas w hW
  have hFrame : inFrame P q.val = unipotent 1 ∨ inFrame P q.val = -unipotent 1 :=
    sl_mk_eq_sign _ _ hQ
  have hQPar : IsParabolicPSL (l.equivalence q : PSL2) := by
    have he : (l.equivalence q : PSL2) =
        (QuotientGroup.mk P : PSL2) * leafTranslation * (QuotientGroup.mk P : PSL2)⁻¹ := by
      rw [←l.projects]
      have h := congrArg (fun a : PSL2 => (QuotientGroup.mk P : PSL2) * a *
        (QuotientGroup.mk P : PSL2)⁻¹) hQ
      unfold inFrame at h
      simp only [QuotientGroup.mk_mul,QuotientGroup.mk_inv] at h
      convert h using 1
      · group
      · rfl
    rw [he]
    exact (isParabolicPSL_conjugate_iff _ _).mpr leafTranslation_parabolic
  let Q : primitiveParabolics l.group :=
    ⟨q,hq,(WP.V5.Spectral.ActualCuspCountProof.lift_parabolic_iff_trace Γ l _ hq).mp hQPar,hqPow⟩
  obtain ⟨a,hA,hDistinct⟩ := exists_actual_finite_origin_primitive D
  obtain ⟨m,hm⟩ := upper_in_frame_is_power l.group P q a.val Q.property hFrame
    (inFrame_lower_entry_zero_of_left P a.val.val (finite_origin_unit_frame_first_entry t) hA)
  rcases primitive_zpow_exponent q a.val a.property.1 a.property.2.2 m hm with h | h
  all_goals
    have hClass : Quotient.mk (parabolicCuspSetoid l.group) Q =
        Quotient.mk (parabolicCuspSetoid l.group) a :=
      (parabolicCuspClass_eq_iff l.group Q a).mpr
        ⟨1,by simp [Q, hm, h]⟩
    exact exists_actual_finite_labelled_cusps_of_last_frame D Q P
      (fun v => hClass.symm ▸ hDistinct v) hFrame

end WP.V5.Brownian.BC.FiniteForestGeometry
