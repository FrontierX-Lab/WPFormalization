import Papers.WP.Proof.AlgebraicGeometry.ActualClosedMarkGlobalLift

/-! Glue two values on an arbitrary original open, retaining their
restriction identities and the corresponding uniqueness principle. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves

variable {X Y Z : Scheme.{0}} {U V W : X.Opens}
    (a : U ≤ W) (b : V ≤ W) (h : W ≤ U ⊔ V)

private def dualChartCover : W.toScheme.OpenCover :=
  let T : Bool → X.Opens := fun i => if i then V else U
  let k : ∀ i, T i ≤ W := fun i => by cases i <;> assumption
  Scheme.Cover.mkOfCovers Bool (fun i => (T i).toScheme) (fun i => X.homOfLE (k i))
    (by
      intro x
      rcases h x.property with hu | hv
      · refine ⟨false,⟨⟨x.val,hu⟩,?_⟩⟩
        apply W.ι.isOpenEmbedding.injective
        rw [← Scheme.Hom.comp_apply, Scheme.homOfLE_ι]
        rfl
      · refine ⟨true,⟨⟨x.val,hv⟩,?_⟩⟩
        apply W.ι.isOpenEmbedding.injective
        rw [← Scheme.Hom.comp_apply, Scheme.homOfLE_ι]
        rfl)
    (fun _ => inferInstance)

private theorem common {T : Scheme.{0}} (u : U.toScheme ⟶ Y) (v : V.toScheme ⟶ Y)
    (he : X.homOfLE (show U ⊓ V ≤ U from inf_le_left) ≫ u =
      X.homOfLE (show U ⊓ V ≤ V from inf_le_right) ≫ v)
    (l : T ⟶ U.toScheme) (r : T ⟶ V.toScheme)
    (hlr : l ≫ X.homOfLE a = r ≫ X.homOfLE b) : l ≫ u = r ≫ v := by
  have hlr' := congrArg (· ≫ W.ι) hlr
  rw [Category.assoc, Category.assoc, Scheme.homOfLE_ι, Scheme.homOfLE_ι] at hlr'
  let p := isPullback_opens_inf U V
  have he' := congrArg (p.lift l r hlr' ≫ ·) he
  rw [← Category.assoc, ← Category.assoc (p.lift _ _ _), p.lift_fst, p.lift_snd] at he'
  exact he'

include h

set_option maxHeartbeats 900000 in
-- Evaluate the actual open cover with its four overlap conditions.
/-- Compatible maps on the original opens define an actual map out of their union. -/
theorem actualTwoOpenComparison_glue (u : U.toScheme ⟶ Y) (v : V.toScheme ⟶ Y)
    (he : X.homOfLE (show U ⊓ V ≤ U from inf_le_left) ≫ u =
      X.homOfLE (show U ⊓ V ≤ V from inf_le_right) ≫ v) :
    ∃ w : W.toScheme ⟶ Y, X.homOfLE a ≫ w = u ∧ X.homOfLE b ≫ w = v := by
  let C := dualChartCover a b h
  let f : ∀ i : C.I₀, C.X i ⟶ Y
    | false => u
    | true => v
  have hf : ∀ i j, pullback.fst (C.f i) (C.f j) ≫ f i = pullback.snd _ _ ≫ f j := by
    intro i j
    cases i <;> cases j
    · exact congrArg (· ≫ _) ((cancel_mono _).mp pullback.condition)
    · exact common a b u v he _ _ pullback.condition
    · exact (common a b u v he _ _ pullback.condition.symm).symm
    · exact congrArg (· ≫ _) ((cancel_mono _).mp pullback.condition)
  exact ⟨C.glueMorphisms f hf, C.ι_glueMorphisms f hf false, C.ι_glueMorphisms f hf true⟩

/-- The same cover detects equalities of morphisms on the union. -/
theorem actualTwoOpenComparison_ext {w w' : W.toScheme ⟶ Z}
    (hu : X.homOfLE a ≫ w = X.homOfLE a ≫ w')
    (hv : X.homOfLE b ≫ w = X.homOfLE b ≫ w') : w = w' := by
  apply (dualChartCover a b h).hom_ext
  intro i
  cases i
  · exact hu
  · exact hv

end WP.AlgebraicGeometry.MarkedCurves
