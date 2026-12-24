import Papers.WP.Proof.AlgebraicGeometry.ActualAffineTargetSectionMap
import Mathlib.AlgebraicGeometry.Modules.Tilde

/-! The pointwise adjunct of a genuine affine pullback respects
restriction to an original subopen and its original coefficient map. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace

namespace WP.AlgebraicGeometry.MarkedCurves

variable {T : CommRingCat.{0}} {X : Scheme.{0}} (v : Spec T ⟶ X)
  {M : X.Modules} {N : (Spec T).Modules}
  (t : M ⟶ (Scheme.Modules.pushforward v).obj N)

/-- The adjunct component on an original open containing the affine
source, transported to the literal top of the source affine scheme. -/
def affinePushforwardAdjointTop {U : X.Opens} (e : v ⁻¹ᵁ U = ⊤) (x : Γ(M, U)) : Γ(N, ⊤) :=
  N.presheaf.map (eqToHom e.symm).op (t.app U x)

set_option maxHeartbeats 1400000 in
-- The two transports coincide by naturality of the literal pushforward component.
/-- Restricting the original open while it still contains the entire
affine source leaves the transported adjunct section unchanged. -/
theorem affinePushforwardAdjointTop_restrict {U V : X.Opens} (i : V ≤ U)
    (eU : v ⁻¹ᵁ U = ⊤) (eV : v ⁻¹ᵁ V = ⊤) (x : Γ(M, U)) :
    affinePushforwardAdjointTop v t eV (M.presheaf.map (homOfLE i).op x) =
      affinePushforwardAdjointTop v t eU x := by
  let r := (homOfLE i).op
  let q := ((Opens.map v.base).map (homOfLE i)).op
  have hn := ConcreteCategory.congr_hom (((Scheme.Modules.toPresheaf X).map t).naturality r) x
  change t.app V (M.presheaf.map r x) = N.presheaf.map q (t.app U x) at hn
  rw [affinePushforwardAdjointTop, affinePushforwardAdjointTop, hn]
  change (N.presheaf.map q ≫ N.presheaf.map (eqToHom eV.symm).op) (t.app U x) = _
  rw [← N.presheaf.map_comp]
  rw [show q ≫ (eqToHom eV.symm).op = (eqToHom eU.symm).op from Subsingleton.elim _ _]

set_option maxHeartbeats 1600000 in
-- The actual pushforward line retains the coefficient action of the original ring morphism.
/-- The transported adjunct of an original scalar multiple is the
literal affine scalar pullback times the transported adjunct. -/
theorem affinePushforwardAdjointTop_smul {U : X.Opens} (e : v ⁻¹ᵁ U = ⊤)
    (a : Γ(X, U)) (x : Γ(M, U)) :
    affinePushforwardAdjointTop v t e (a • x) =
      (affineTargetSectionMap v e a) • affinePushforwardAdjointTop v t e x := by
  let r := (eqToHom e.symm).op
  let q : Γ(M, U) → Γ(N, v ⁻¹ᵁ U) := fun y ↦ t.app U y
  have ha : q (a • x) = v.app U a • q x := (t.val.app (op U)).hom.map_smul a x
  change N.presheaf.map r (q (a • x)) =
    (affineTargetSectionMap v e a) • N.presheaf.map r (q x)
  rw [ha]
  change N.val.map r (v.app U a • q x) = _
  rw [N.val.map_smul]
  change (Spec T).presheaf.map r (v.app U a) • (N.presheaf.map r (q x)) = _
  rw [Scheme.Modules.smul_Spec_def]
  have hTop : (Spec T).presheaf.map (⊤ : (Spec T).Opens).leTop.op = 𝟙 _ := by
    rw [show (⊤ : (Spec T).Opens).leTop.op = 𝟙 _ from Subsingleton.elim _ _]
    exact (Spec T).presheaf.map_id _
  rw [hTop]
  change (Spec T).presheaf.map r (v.app U a) • (N.presheaf.map r (q x)) =
    (Scheme.ΓSpecIso T).inv (affineTargetSectionMap v e a) • (N.presheaf.map r (q x))
  have hr := ConcreteCategory.congr_hom (Scheme.ΓSpecIso T).hom_inv_id
    ((Spec T).presheaf.map r (v.app U a))
  rw [affineTargetSectionMap_eq_app_transport]
  exact congrArg (fun c : Γ(Spec T, ⊤) ↦ c • (N.presheaf.map r (q x))) hr.symm

end WP.AlgebraicGeometry.MarkedCurves
