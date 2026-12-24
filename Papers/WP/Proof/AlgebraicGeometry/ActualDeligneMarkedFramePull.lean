import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneUnitSectionTransport

/-! Frame coefficients at the top section under a genuine change of scalars. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves.Deligne

open Opposite WP.Geometry.ModuleHomSheaf.Pullback
open WP.Geometry.ModuleHomSheaf.UnitPullback WP.Geometry.SectionConormal
open WP.Geometry.IntrinsicConormalMatching.Coherence

namespace Sections

variable {S T : Scheme.{0}} {M : S.Modules} {N : T.Modules}
    (t : T ⟶ S) (a : (Scheme.Modules.pullback t).obj M ⟶ N)
    (x : unit S ≅ M) (y : unit T ≅ N)

variable (V : Γ(M, ⊤) ≃ₗ[Γ(S, ⊤)] Γ(S, ⊤)) (W : Γ(N, ⊤) ≃ₗ[Γ(T, ⊤)] Γ(T, ⊤))

theorem unit_vector (z : Γ(M, ⊤)) (r : Γ(S, ⊤)) (hz : V z = 1) :
    V (x.hom.app ⊤ r) = r * V (x.hom.app ⊤ (1 : Γ(S, ⊤))) ∧
      x.hom.app ⊤ (1 : Γ(S, ⊤)) = V (x.hom.app ⊤ (1 : Γ(S, ⊤))) • z := by
  constructor
  · have ht : x.hom.app ⊤ r = r • x.hom.app ⊤ (1 : Γ(S, ⊤)) := by
      let m := (x.hom.val.app (op ⊤)).hom
      change m r = r • m (1 : Γ(S, ⊤))
      rw [← map_smul]
      exact congrArg m (mul_one r).symm
    rw [ht, map_smul, smul_eq_mul]
  · apply V.injective
    rw [map_smul, hz, smul_eq_mul, mul_one]

theorem coefficient_section (u : Γ(N, ⊤)) :
    W u = (show Γ(T, ⊤) from y.inv.app ⊤ u) * W (y.hom.app ⊤ (1 : Γ(T, ⊤))) := by
  have h := (unit_vector y W (W.symm 1) (y.inv.app ⊤ u) (W.apply_symm_apply _)).1
  have he : y.hom.app ⊤ (y.inv.app ⊤ u) = u := by
    change (y.inv ≫ y.hom).app ⊤ u = u
    rw [Iso.inv_hom_id]
    rfl
  rw [he] at h
  exact h

theorem unit_transport (z : Γ(M, ⊤)) (hz : V z = 1) :
    t.appTop (V (x.hom.app ⊤ (1 : Γ(S, ⊤)))) * W (send t a (U := ⊤) (V := ⊤) le_rfl z) =
      unitCoefficient ((framePullback t x).hom ≫ a ≫ y.inv) *
        W (y.hom.app ⊤ (1 : Γ(T, ⊤))) := by
  let s := x.hom.app ⊤ (1 : Γ(S, ⊤))
  have h := coefficient_section y W (send t a (U := ⊤) (V := ⊤) le_rfl s)
  have h₁ : y.inv.app ⊤ (send t a (U := ⊤) (V := ⊤) le_rfl s) =
      unitCoefficient ((framePullback t x).hom ≫ a ≫ y.inv) := by
    unfold s
    rw [send_generator]
    rfl
  rw [h₁, show s = _ from (unit_vector x V z 1 hz).2, send_smul, map_smul, smul_eq_mul] at h
  exact h

end Sections

end WP.AlgebraicGeometry.MarkedCurves.Deligne
