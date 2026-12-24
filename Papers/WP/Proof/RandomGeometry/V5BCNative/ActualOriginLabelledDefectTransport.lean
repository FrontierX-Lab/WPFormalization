import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualOriginContactDefectTransport
import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualFiniteLeafHorocycles
import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedOriginKleinPeripheralTransport

/-! The physical contact defect transforms on the exact original labelled PSL quotient. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped UpperHalfPlane MatrixGroups
open WP.Geometry.HyperbolicGaussBonnet WP.Geometry.HyperbolicModel
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.V5.Spectral.ConjugateExponentProof WP.V5.Stage1.CuspFourier

namespace WP.V5.Brownian.BC

set_option maxHeartbeats 1700000 in
-- The original target origin is allowed the actual deck translate supplied by its cusp label.
/-- An actual labelled projective conjugacy transports the original four-contact determinant
zero locus to the very same four target cusp lifts. -/
theorem actual_origin_four_contact_defect_labelled_psl_transport
    {Γ Λ : SurfaceGroup} {n m : ℕ} (C : LabelledCuspGeometry Γ n)
    (D : LabelledCuspGeometry Λ m) (i : Fin n) (j : Fin m) (A : SL(2, ℝ))
    (hDeck : Γ.val.group.map (MulAut.conj (QuotientGroup.mk A : PSL2)).toMonoidHom = Λ.val.group)
    (d : D.lift.group)
    (hLabel : let g : PSL2 := QuotientGroup.mk A
      let h := D.lift.equivalence d
      g * (C.peripheral.generator i : PSL2) * g⁻¹ =
        (h : PSL2) * (D.peripheral.generator j : PSL2) * (h : PSL2)⁻¹)
    (a : Fin 4 → C.lift.group) :
    let g : PSL2 := QuotientGroup.mk A
    let P := C.atlas.scaling (C.labels i)
    let Q := D.atlas.scaling (D.labels j)
    ∃ b : Fin 4 → D.lift.group,
      (∀ k, (D.lift.equivalence (b k) : PSL2) =
        (g * (C.lift.equivalence (a k) : PSL2) * g⁻¹) * (D.lift.equivalence d : PSL2)) ∧
      (actualOriginFourContactDefect (fun k => Q⁻¹ * (((b k)⁻¹ : D.lift.group) : SL(2, ℝ))) = 0 ↔
        actualOriginFourContactDefect
          (fun k => P⁻¹ * (((a k)⁻¹ : C.lift.group) : SL(2, ℝ))) = 0) := by
  intro g P Q
  let Q' := (d : SL(2, ℝ)) * Q
  let e := C.lift.equivalence.trans ((conjugateDeckEquiv Γ Λ g hDeck).trans D.lift.equivalence.symm)
  let b (k : Fin 4) := e (a k) * d
  have hE (k : Fin 4) : (D.lift.equivalence (e (a k)) : PSL2) =
      g * (C.lift.equivalence (a k) : PSL2) * g⁻¹ := by
    have he : D.lift.equivalence (e (a k)) =
        conjugateDeckEquiv Γ Λ g hDeck (C.lift.equivalence (a k)) :=
      D.lift.equivalence.apply_symm_apply _
    rw [he,conjugateDeckEquiv_coe]
  refine ⟨b,fun k => ?_,?_⟩
  · rw [show b k = e (a k) * d from rfl,map_mul,Subgroup.coe_mul,hE]
  let B := (Q')⁻¹ * A * P
  have hPole := actual_labelled_cusp_klein_pole_transport_of_conjugacy C D i j A d hLabel
  have hQI : Q'⁻¹ = Q⁻¹ * ((d⁻¹ : D.lift.group) : SL(2, ℝ)) := by
    simp only [Q',mul_inv_rev,Subgroup.coe_inv]
  have hB : B 1 0 = 0 := by
    apply actual_origin_upper_frame_of_ideal_transport P Q' A
    rw [hQI]
    exact hPole
  let M (k : Fin 4) := P⁻¹ * (((a k)⁻¹ : C.lift.group) : SL(2, ℝ))
  let N (k : Fin 4) := Q⁻¹ * (((b k)⁻¹ : D.lift.group) : SL(2, ℝ))
  apply actual_origin_four_contact_defect_physical_transport M N A⁻¹ B hB
  intro k
  apply sl2_eq_or_eq_neg_of_projective_eq
  have hRep : (QuotientGroup.mk ((e (a k) : D.lift.group) : SL(2, ℝ)) : PSL2) =
      (QuotientGroup.mk (A * (a k : SL(2, ℝ)) * A⁻¹) : PSL2) := by
    rw [D.lift.projects,QuotientGroup.mk_mul,QuotientGroup.mk_mul,
      QuotientGroup.mk_inv,C.lift.projects]
    exact hE k
  have hRepInv : (QuotientGroup.mk ((((e (a k))⁻¹ : D.lift.group)) : SL(2, ℝ)) : PSL2) =
      (QuotientGroup.mk (A * (((a k)⁻¹ : C.lift.group) : SL(2, ℝ)) * A⁻¹) : PSL2) := by
    have h := congrArg Inv.inv hRep
    rw [←QuotientGroup.mk_inv,←QuotientGroup.mk_inv,mul_inv_rev,mul_inv_rev,inv_inv] at h
    simpa only [Subgroup.coe_inv,mul_assoc] using h
  have hM : B * M k * A⁻¹ = Q'⁻¹ * (A * (((a k)⁻¹ : C.lift.group) : SL(2, ℝ)) * A⁻¹) := by
    dsimp only [B,M]
    group
  have hN : N k = Q'⁻¹ * (((e (a k))⁻¹ : D.lift.group) : SL(2, ℝ)) := by
    rw [hQI]
    simp only [N,b,mul_inv_rev,Subgroup.coe_mul,mul_assoc]
  have h := congrArg (fun x : PSL2 => (QuotientGroup.mk Q'⁻¹ : PSL2) * x) hRepInv.symm
  simpa only [hM,hN,QuotientGroup.mk_mul] using h

end WP.V5.Brownian.BC
