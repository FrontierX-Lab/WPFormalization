import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedOriginKleinLabelledDecoder
import Papers.WP.Proof.Geometry.FiniteFramedIdealCuspLocations
import Papers.WP.Proof.Spectral.Funnel.ConjugateExponent.ActualConjugateExponent

/-! The decoder consumes the actual PSL deck and peripheral conjugacies
already present in the original finite Weil–Petersson dictionary. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Metric
open scoped UpperHalfPlane MatrixGroups
open WP.Geometry.HyperbolicGaussBonnet WP.Geometry.HyperbolicCusps
open WP.Geometry.HyperbolicDirichlet WP.Geometry.HyperbolicMargulis
open WP.Geometry.HyperbolicModel.Axial.AxisClassification

namespace WP.V5.Brownian.BC
open Common WP.V5.Brownian.BC.Geometry WP.V5.Local WP.V5.Local.Representation
open WP.V5.Local.WPSource WP.V5.Spectral.ConjugateExponentProof WP.V5.Stage1.CuspFourier

/-- An actual marked PSL cusp-generator conjugacy transports its
physical ideal pole, including the specified target deck translate. -/
theorem actual_labelled_cusp_klein_pole_transport_of_conjugacy
    {Γ Λ : SurfaceGroup} {n m : ℕ} (C : LabelledCuspGeometry Γ n) (D : LabelledCuspGeometry Λ m)
    (i : Fin n) (j : Fin m) (A : SL(2, ℝ)) (d : D.lift.group)
    (h : let a : PSL2 := QuotientGroup.mk A
         let b := D.lift.equivalence d
         a * (C.peripheral.generator i : PSL2) * a⁻¹ =
           (b : PSL2) * (D.peripheral.generator j : PSL2) * (b : PSL2)⁻¹) :
    let P := C.atlas.scaling (C.labels i)
    let Q := D.atlas.scaling (D.labels j)
    kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ A) (originKleinPole P⁻¹) =
      originKleinPole (Q⁻¹ * ((d⁻¹ : D.lift.group) : SL(2, ℝ))) := by
  intro P Q
  let U : SL(2, ℝ) := C.atlas.generator (C.labels i)
  let V : SL(2, ℝ) := D.atlas.generator (D.labels j)
  let B : SL(2, ℝ) := d
  let p := originKleinPole P⁻¹
  let K := kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ A)
  have hU : (QuotientGroup.mk U : PSL2) = (C.peripheral.generator i : PSL2) :=
    (C.lift.projects (C.atlas.generator (C.labels i))).trans (C.generator_eq i).symm
  have hV : (QuotientGroup.mk V : PSL2) = (D.peripheral.generator j : PSL2) :=
    (D.lift.projects (D.atlas.generator (D.labels j))).trans (D.generator_eq j).symm
  have hB : (QuotientGroup.mk B : PSL2) = (D.lift.equivalence d : PSL2) := D.lift.projects d
  have hMk : (QuotientGroup.mk (A * U * A⁻¹) : PSL2) =
      (QuotientGroup.mk (B * V * B⁻¹) : PSL2) := by
    simp only [QuotientGroup.mk_mul,QuotientGroup.mk_inv,hU,hV,hB]
    exact h
  have hForm : inFrame P U = unipotent 1 ∨ inFrame P U = -unipotent 1 :=
    atlas_generator_signed_frame C.lift.group C.atlas (C.labels i)
  have hFix : kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ U) p = p := by
    dsimp only [p]
    rw [originKleinPole_eq_actual_ideal_point P⁻¹,inv_inv]
    exact framed_parabolic_klein_pole_fixed P U 1 hForm
  have hp : p ∈ closedBall (0 : ℂ) 1 :=
    mem_closedBall.mpr (by rw [dist_zero_right,show ‖p‖ = 1 from originKleinPole_norm _])
  have hKp : K p ∈ closedBall (0 : ℂ) 1 := kleinAction_maps_closedDisk _ hp
  have hKP := klein_conjugate_fixes A U p hp hFix
  have hEq := slKleinAction_eq_of_mk_eq_closed _ _ hMk hKp
  change kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ (A * U * A⁻¹)) (K p) = K p at hKP
  rw [hEq] at hKP
  have hFrame : inFrame (B * Q) (B * V * B⁻¹) = inFrame Q V := by dsimp only [inFrame]; group
  have hForm' : inFrame (B * Q) (B * V * B⁻¹) = unipotent 1 ∨
      inFrame (B * Q) (B * V * B⁻¹) = -unipotent 1 := by
    rw [hFrame]
    exact atlas_generator_signed_frame D.lift.group D.atlas (D.labels j)
  have hP := framed_parabolic_klein_fixed_unique (B * Q) (B * V * B⁻¹) 1 one_ne_zero
    hForm' (K p) (by simpa only [mem_closedBall,dist_zero_right] using hKp) hKP
  change K p = originKleinPole (Q⁻¹ * B⁻¹)
  rw [originKleinPole_eq_actual_ideal_point,mul_inv_rev,inv_inv,inv_inv]
  exact hP

/-- Actual PSL deck conjugacy becomes the precise equivariance of the
two existing coherent lifts. No agreement of lift signs is required. -/
theorem actual_coherent_lift_equivariance_of_psl_conjugacy
    {Γ Λ : SurfaceGroup} (L : SL2Lift (Deck Γ)) (M : SL2Lift (Deck Λ))
    (A : SL(2, ℝ))
    (h : Γ.val.group.map (MulAut.conj (QuotientGroup.mk A : PSL2)).toMonoidHom = Λ.val.group) :
    ∃ e : L.group ≃* M.group, ∀ (a : L.group) (z : ℍ),
      (e a : SL(2, ℝ)) • (A • z) = A • ((a : SL(2, ℝ)) • z) := by
  let g : PSL2 := QuotientGroup.mk A
  let f := conjugateDeckEquiv Γ Λ g h
  let e := L.equivalence.trans (f.trans M.equivalence.symm)
  refine ⟨e,fun a z => ?_⟩
  rw [←mk_smul (e a : SL(2, ℝ)),←mk_smul A,←mk_smul (a : SL(2, ℝ)),
    M.projects,L.projects]
  change (M.equivalence (e a) : PSL2) • (g • z) = g • ((L.equivalence a : PSL2) • z)
  have ha : M.equivalence (e a) = f (L.equivalence a) := M.equivalence.apply_symm_apply _
  rw [ha,conjugateDeckEquiv_coe,←mul_smul,inv_mul_cancel_right,mul_smul]

end WP.V5.Brownian.BC
