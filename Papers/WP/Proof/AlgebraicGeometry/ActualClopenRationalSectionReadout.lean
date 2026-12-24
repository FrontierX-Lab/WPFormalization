import Papers.WP.Proof.AlgebraicGeometry.ActualRationalOpenSectionEvaluation
import Papers.WP.Proof.AlgebraicGeometry.ActualClopenSectionRingProduct

/-! Each original rational point evaluates the appropriate actual restriction of
sections in the clopen normalization product. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory Opposite

namespace WP.AlgebraicGeometry.MarkedCurves

variable {K : Type} [Field K] {X Y : Scheme.{0}}
    (f : Y ⟶ X) [IsOpenImmersion f] (hf : IsClosed (Set.range f)) (U : X.Opens)

private abbrev V := f ⁻¹ᵁ U
private abbrev C := actualClopenComplement f hf ⊓ U

/-- The original clopen factor of a rational evaluation on the normalized open. -/
theorem actualClopenRationalSectionReadout_left
    (p : Spec (CommRingCat.of K) ⟶ (V f U).toScheme) (r : Γ(X, U)) :
    actualRationalOpenSectionEvaluation U (p ≫ f.resLE U (V f U) le_rfl) r =
      actualRationalOpenSectionEvaluation (V f U) p
        ((actualClopenSectionRingProduct f hf U r).1) := by
  change actualRationalOpenSectionEvaluation U (p ≫ f.resLE U (V f U) le_rfl) r =
    actualRationalOpenSectionEvaluation (V f U) p (f.app U r)
  rw [← f.appLE_eq_app]
  exact (actualRationalOpenSectionEvaluation_appLE f le_rfl p r).symm

/-- The actual complementary clopen factor supplies the evaluation at a retained point. -/
theorem actualClopenRationalSectionReadout_right
    (p : Spec (CommRingCat.of K) ⟶ (C f hf U).toScheme) (r : Γ(X, U)) :
    actualRationalOpenSectionEvaluation U (p ≫ X.homOfLE (inf_le_right : C f hf U ≤ U)) r =
      actualRationalOpenSectionEvaluation (C f hf U) p
        ((actualClopenSectionRingProduct f hf U r).2) := by
  let h : C f hf U ≤ (𝟙 X) ⁻¹ᵁ U :=
    show C f hf U ≤ U from inf_le_right
  let i : X ⟶ X := 𝟙 X
  have hMor : i.resLE U (C f hf U) h = X.homOfLE inf_le_right :=
    Scheme.Hom.resLE_id inf_le_right
  rw [← hMor, ← actualRationalOpenSectionEvaluation_appLE _ h p r]
  have hApp : i.appLE U (C f hf U) h =
      X.presheaf.map (homOfLE (inf_le_right : C f hf U ≤ U)).op := by
    rw [Scheme.Hom.appLE, Scheme.Hom.id_app, Category.id_comp]
  change actualRationalOpenSectionEvaluation (C f hf U) p (i.appLE U (C f hf U) h r) =
    actualRationalOpenSectionEvaluation (C f hf U) p
      (X.presheaf.map (homOfLE (inf_le_right : C f hf U ≤ U)).op r)
  rw [hApp]

end WP.AlgebraicGeometry.MarkedCurves
