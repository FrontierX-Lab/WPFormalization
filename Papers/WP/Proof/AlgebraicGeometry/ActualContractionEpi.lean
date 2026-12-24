import Papers.WP.Proof.AlgebraicGeometry.ActualContractionStructureSheafDescent

/-! An actual surjective contraction with unchanged structure sheaf is an epimorphism. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

namespace WP.AlgebraicGeometry.MarkedCurves

/-- The actual surjective contraction cancels scheme morphisms once its
open-section maps identify the actual original structure sheaf. -/
theorem actualContraction_epi_of_surjective_sections {E X : Scheme.{0}} (c : E ⟶ X)
    (hSurj : Function.Surjective c) (hApp : ∀ U : X.Opens, IsIso (c.app U)) : Epi c := by
  constructor
  intro Z f g h
  have hb : f.base = g.base := by
    ext x
    obtain ⟨y, rfl⟩ := hSurj x
    exact congrArg (fun u : E ⟶ Z => u y) h
  apply Scheme.Hom.ext hb
  intro U
  let a : g ⁻¹ᵁ U = f ⁻¹ᵁ U := congrArg (fun k => (Opens.map k).obj U) hb.symm
  let i : op (f ⁻¹ᵁ U) ⟶ op (g ⁻¹ᵁ U) := (eqToHom a).op
  let : IsIso (c.app (g ⁻¹ᵁ U)) := hApp _
  apply (cancel_mono (c.app (g ⁻¹ᵁ U))).mp
  calc
    _ = (c ≫ f).app U ≫ E.presheaf.map ((Opens.map c.base).map i.unop).op := by
      change (f.app U ≫ X.presheaf.map i) ≫ c.app (g ⁻¹ᵁ U) = _
      rw [Category.assoc, c.naturality i, ← Category.assoc, Scheme.Hom.comp_app]
    _ = _ := by
      have hApp' := (c ≫ g).congr_app h.symm U
      rw [Scheme.Hom.comp_app] at hApp'
      exact hApp'.symm

end WP.AlgebraicGeometry.MarkedCurves
