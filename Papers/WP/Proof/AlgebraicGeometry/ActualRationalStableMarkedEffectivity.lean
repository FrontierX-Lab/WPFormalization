import Papers.WP.Proof.AlgebraicGeometry.ActualMarkedClosedCoverDescent
import Papers.WP.Proof.AlgebraicGeometry.ActualRationalStableMarkedReflection
import Papers.WP.Proof.AlgebraicGeometry.ActualFppfOrderedSectionDescent

/-! Once the unmarked rational scheme is recovered with its actual
Cartesian cover, the compatible ordered sections and stability descend. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves

/-- The compatible original ordered marks and all stability data are
effective along an actual fppf cover of an already descended rational curve. -/
theorem exists_original_stableMarkedFamily_of_fppf_scheme_recovery
    {S T X : Scheme.{0}} {g n : ℕ}
    (qS : S ⟶ Spec (CommRingCat.of ℚ)) (p : X ⟶ S)
    (u : T ⟶ S) [Surjective u] [Flat u] [LocallyOfFinitePresentation u]
    (G : StableMarkedCurveFamily T g n) (e : G.prestable.curve ≅ pullback p u)
    (he : e.hom ≫ pullback.snd p u = G.prestable.projection)
    (hMark : ∀ i, pullback.fst u u ≫ (G.prestable.marks i ≫ e.hom) ≫ pullback.fst p u =
      pullback.snd u u ≫ (G.prestable.marks i ≫ e.hom) ≫ pullback.fst p u) :
    ∃ (F : StableMarkedCurveFamily S g n) (hX : F.prestable.curve = X),
      F.prestable.projection = eqToHom hX ≫ p ∧ Nonempty (cartesianStableFamily F u ≅ G) := by
  let m (i : Fin n) := G.prestable.marks i ≫ e.hom
  have hm (i : Fin n) : m i ≫ pullback.snd p u = 𝟙 T := by
    rw [show m i = G.prestable.marks i ≫ e.hom from rfl, Category.assoc, he,
      G.prestable.section_eq]
  obtain ⟨s, ⟨hs, hRead⟩, _⟩ := existsUnique_original_cartesianMarks_of_fppf p u m hm hMark
  let a : MarkedFamilyIso G.prestable.projection (pullback.snd p u) G.prestable.marks
      (cartesianMarks p u s hs) := ⟨e, he, fun i => (hRead i).symm⟩
  let G₁ := stableMarkedCurveFamilyOfMarkedIso G (pullback.snd p u) (cartesianMarks p u s hs) a
  obtain ⟨F, hX, hP, _, ⟨b⟩⟩ := exists_stableMarkedCurveFamily_of_rational_fppf_pullback
    qS p u s hs G₁ rfl (by simp; rfl) (fun i => by simp; rfl)
  let c : G₁ ≅ G := {
    hom := a.symm
    inv := a
    hom_inv_id := MarkedFamilyIso.ext_iso (Iso.ext a.iso.inv_hom_id)
    inv_hom_id := MarkedFamilyIso.ext_iso (Iso.ext a.iso.hom_inv_id) }
  exact ⟨F, hX, hP, ⟨b ≪≫ c⟩⟩

end WP.AlgebraicGeometry.MarkedCurves
