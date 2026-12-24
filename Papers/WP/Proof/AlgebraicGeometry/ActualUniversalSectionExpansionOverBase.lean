import Papers.WP.Proof.AlgebraicGeometry.ActualUniversalMarkedSectionPullback

/-! Expand the original family at any section, including a section through a node.
The target of the contraction is the given curve over its original base. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves

variable {S : Scheme.{0}} [IsLocallyNoetherian S] [S.IsSeparated] {g : ℕ}
    (F : StableMarkedCurveFamily S g 0) (s : S ⟶ F.prestable.curve)
    (hs : s ≫ F.prestable.projection = 𝟙 S)

private abbrev p := F.prestable.projection
private abbrev E := actualMarkedFamilyOfUniversalSection F s
private abbrev a := actualPullbackUniversalSectionContraction F s
private abbrev b := (iteratedPullbackIso (p F) (p F) s).hom ≫ pullback.fst (p F) (s ≫ p F)

/-- The map from the stable expansion to the original unmarked family. -/
def actualUniversalExpansionToOriginal : (E F s).prestable.curve ⟶ F.prestable.curve :=
  actualUniversalSectionContraction F s ≫ pullback.fst (p F) (s ≫ p F)

/-- Even at a node the expanded smooth mark maps to the supplied section. -/
theorem actualUniversalExpansionToOriginal_mark :
    (E F s).prestable.marks 0 ≫ actualUniversalExpansionToOriginal F s = s := by
  rw [actualUniversalExpansionToOriginal, ← Category.assoc,
    actualUniversalSectionContraction_mark, pullback.lift_fst]

include hs in
/-- The contraction is over the identity of the original base. -/
theorem actualUniversalExpansionToOriginal_over :
    actualUniversalExpansionToOriginal F s ≫ p F = (E F s).prestable.projection := by
  have hproj : actualUniversalSectionContraction F s ≫ pullback.snd (p F) (s ≫ p F) =
      (E F s).prestable.projection := by
    rw [actualUniversalSectionContraction, Category.assoc, iteratedPullbackIso_snd]
    exact actualPullbackUniversalSectionContraction_snd F s
  rw [actualUniversalExpansionToOriginal, Category.assoc, pullback.condition,
    ← Category.assoc, hproj, show s ≫ p F = 𝟙 S from hs, Category.comp_id]

omit [IsLocallyNoetherian S] [S.IsSeparated] in
include hs in
private theorem originalIso : IsIso (b F s) := by
  let _ : IsIso (s ≫ p F) := by rw [show s ≫ p F = 𝟙 S from hs]; infer_instance
  unfold b
  infer_instance

include hs in
private theorem originalEpi : Epi (actualUniversalExpansionToOriginal F s) := by
  let _ : IsIso (b F s) := originalIso F s hs
  let _ : Epi (a F s) := actualPullbackUniversalSectionContraction_epi F s
  rw [actualUniversalExpansionToOriginal, actualUniversalSectionContraction, Category.assoc]
  exact inferInstanceAs (Epi (a F s ≫ b F s))

include hs in
/-- Morphisms constant on the point fibres descend uniquely to the given curve. -/
theorem actualUniversalExpansionToOriginal_existsUnique_desc
    {Z : Scheme.{0}} (m : (E F s).prestable.curve ⟶ Z)
    (hm : ∀ x y, actualUniversalExpansionToOriginal F s x =
      actualUniversalExpansionToOriginal F s y → m x = m y) :
    ∃! u : F.prestable.curve ⟶ Z, actualUniversalExpansionToOriginal F s ≫ u = m := by
  let _ : IsIso (b F s) := originalIso F s hs
  let _ : Epi (actualUniversalExpansionToOriginal F s) := originalEpi F s hs
  have he : actualUniversalExpansionToOriginal F s = a F s ≫ b F s := Category.assoc _ _ _
  obtain ⟨v,hv,_⟩ := actualPullbackUniversalSectionContraction_existsUnique_desc F s m
    (fun x y hxy => hm x y (by rw [he]; exact congrArg (fun z => b F s z) hxy))
  have hw : actualUniversalExpansionToOriginal F s ≫ inv (b F s) ≫ v = m := by
    rw [he, Category.assoc, IsIso.hom_inv_id_assoc]
    exact hv
  exact ⟨_,hw,fun w hw' =>
    (cancel_epi (actualUniversalExpansionToOriginal F s)).mp (hw'.trans hw.symm)⟩

include hs in
/-- No reduction assumption on the test scheme is needed for this criterion. -/
theorem actualUniversalExpansionToOriginal_isIso_iff :
    IsIso (actualUniversalExpansionToOriginal F s) ↔
      Function.Injective (actualUniversalExpansionToOriginal F s) := by
  let c := actualUniversalExpansionToOriginal F s
  constructor
  · intro h
    change IsIso c at h
    exact c.homeomorph.injective
  · intro h
    let _ : Epi c := originalEpi F s hs
    obtain ⟨v,hv,_⟩ := actualUniversalExpansionToOriginal_existsUnique_desc F s hs
      (𝟙 _) (fun _ _ hxy => h hxy)
    have he : c ≫ v = 𝟙 _ := hv
    exact ⟨⟨v,he,(cancel_epi c).mp (by rw [← Category.assoc, he, Category.id_comp,
      Category.comp_id])⟩⟩

end WP.AlgebraicGeometry.MarkedCurves
