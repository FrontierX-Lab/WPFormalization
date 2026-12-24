import Papers.WP.Proof.AlgebraicGeometry.ActualAtlasOverlapOpens

/-! Comparison between the literal overlap opens on the two original
charts, with both original projections retained. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves

variable {X S T : Scheme.{0}} (g : X ⟶ T) (U : X.OpenCover.{0})
  {A : U.I₀ → Scheme.{0}} (p : ∀ j, A j ⟶ S) (q : T ⟶ S)
  (e : ∀ j, U.X j ≅ pullback q (p j))
  (W : ∀ j, U.I₀ → (pullback q (p j)).Opens)
  (hW : ∀ j k, W j k = actualAtlasOverlapOpen U p q e j k)

private abbrev a (j k : U.I₀) := actualAtlasOverlapOpenIso U p q e j k (W j k) (hW j k)

/-- The transition is the literal symmetry of the original scheme
pullback, expressed through the two actual overlap opens. -/
def actualAtlasOriginalOpenTransition (j k : U.I₀) : (W j k).toScheme ≅ (W k j).toScheme :=
  (a U p q e W hW j k).symm ≪≫ pullbackSymmetry _ _ ≪≫ a U p q e W hW k j

@[reassoc (attr := simp)]
theorem actualAtlasOriginalOpenTransition_readout (j k : U.I₀) :
    (a U p q e W hW j k).hom ≫ (actualAtlasOriginalOpenTransition U p q e W hW j k).hom =
      (pullbackSymmetry (U.f j) (U.f k)).hom ≫ (a U p q e W hW k j).hom := by
  simp [actualAtlasOriginalOpenTransition]

theorem actualAtlasOriginalOpenTransition_ground
    (he : ∀ j, (e j).hom ≫ pullback.fst q (p j) = U.f j ≫ g) (j k : U.I₀) :
    (actualAtlasOriginalOpenTransition U p q e W hW j k).hom ≫ (W k j).ι ≫
      pullback.fst q (p k) = (W j k).ι ≫ pullback.fst q (p j) := by
  apply (cancel_epi (a U p q e W hW j k).hom).mp
  simp only [actualAtlasOriginalOpenTransition_readout_assoc,
    actualAtlasOverlapOpenIso_hom_ι_assoc, pullbackSymmetry_hom_comp_fst_assoc, he]
  exact (pullback.condition_assoc (f := U.f j) (g := U.f k) g).symm

theorem actualAtlasOriginalOpenTransition_self (j : U.I₀) :
    (actualAtlasOriginalOpenTransition U p q e W hW j j).hom = 𝟙 _ := by
  apply (cancel_epi (a U p q e W hW j j).hom).mp
  rw [actualAtlasOriginalOpenTransition_readout, Category.comp_id, ← Category.id_comp
    (a U p q e W hW j j).hom]
  congr 1
  apply (cancel_mono (pullback.fst (U.f j) (U.f j))).mp
  rw [pullbackSymmetry_hom_comp_fst, Category.id_comp, fst_eq_snd_of_mono_eq]

end WP.AlgebraicGeometry.MarkedCurves
