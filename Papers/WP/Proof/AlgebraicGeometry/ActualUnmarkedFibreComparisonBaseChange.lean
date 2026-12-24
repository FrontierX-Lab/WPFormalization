import Papers.WP.Proof.AlgebraicGeometry.ActualUnmarkedFibreComparison

/-! Change of affine presentation for the marked curve and the canonical image. -/

noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves

private theorem pasted_field_fibre
    {S T X X' : Scheme.{0}} {p : X ⟶ S} {u : T ⟶ S} {v : X' ⟶ X} {p' : X' ⟶ T}
    (H : IsPullback v p' p u)
    {K : Type} [Field K] {y : Spec (CommRingCat.of K) ⟶ S}
    {z : Spec (CommRingCat.of K) ⟶ T} (hz : z ≫ u = y) :
    ∃ E : pullback p' z ≅ pullback p y, E.hom ≫ pullback.snd p y = pullback.snd p' z := by
  subst y
  have H' := (IsPullback.of_hasPullback p' z).paste_horiz H
  exact ⟨H'.isoPullback, H'.isoPullback_hom_snd⟩

/-- Restrict the original pair of maps by Cartesian squares. A lift of a field
point to the new base identifies both field fibres and both ground maps. -/
theorem actualUnmarkedFibreComparison_of_baseChange
    {S T X Y X' Y' : Scheme.{0}} {p : X ⟶ S} {q : Y ⟶ S} {u : T ⟶ S}
    {v : X' ⟶ X} {w : Y' ⟶ Y} {p' : X' ⟶ T} {q' : Y' ⟶ T}
    (H : IsPullback v p' p u) (G : IsPullback w q' q u)
    {K : Type} [Field K] [CharZero K] {y : Spec (CommRingCat.of K) ⟶ S}
    {z : Spec (CommRingCat.of K) ⟶ T} (hz : z ≫ u = y)
    (h : ActualUnmarkedFibreComparison (pullback.snd p' z) (pullback.snd q' z)) :
    ActualUnmarkedFibreComparison (pullback.snd p y) (pullback.snd q y) := by
  obtain ⟨i, hi⟩ := pasted_field_fibre H hz
  obtain ⟨j, hj⟩ := pasted_field_fibre G hz
  refine actualUnmarkedFibreComparison_of_isos _ _ _ _ i.symm j ?_ hj h
  change i.inv ≫ pullback.snd p' z = _
  rw [← hi, i.inv_hom_id_assoc]

end WP.AlgebraicGeometry.MarkedCurves
