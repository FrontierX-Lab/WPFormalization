import Papers.WP.Proof.AlgebraicGeometry.ActualRelativeCanonicalAtlasRestriction

/-! The actual original chart comparisons give the genuine affine atlas
cocycle and hence original unit frames on the whole line. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

namespace WP.AlgebraicGeometry.MarkedCurves

variable {R : Type} [CommRing R] {X : Scheme.{0}} [X.IsSeparated]
  {p : X ⟶ Spec (CommRingCat.of R)} (F : ∀ z : X, ActualRelativeCanonicalPointFrame p z)

private abbrev O (z : X) := (F z).originalOpen
private abbrev T (i j k : X) := O F i ⊓ (O F j ⊓ O F k)

/-- Compatibility here is the exact sheaf comparison on the original
affine subopen representations of the actual chart intersections. -/
def ActualCanonicalAtlasCompatible : Prop :=
  ∀ (i k : X) {W : X.Opens} (hW : IsAffineOpen W) (m : W ≤ O F i ⊓ O F k),
    let hIK := (F i).intersection_isAffine (F k)
    ((F k).affineLineOnSubopenIso hIK hW m inf_le_right).symm ≪≫
      (Scheme.Modules.pullback (actualAffineSubopenMap hIK hW m)).mapIso
        ((F k).affineLineComparisonSpec (F i) hIK inf_le_right inf_le_left) ≪≫
      (F i).affineLineOnSubopenIso hIK hW m inf_le_left =
    (F k).affineLineComparisonSpec (F i) hW (m.trans inf_le_right) (m.trans inf_le_left)

private theorem transition_diag (i : X) :
    actualOpenUnitIso_restrict (show O F i ≤ O F i ⊓ O F i from le_inf le_rfl le_rfl)
      (actualCanonicalAtlasTransition F i i) = Iso.refl _ := by
  rw [actualCanonicalAtlasTransition_diag]
  apply Iso.ext
  simp [actualOpenUnitIso_restrict]

private theorem transition_triple (compat : ActualCanonicalAtlasCompatible F) (i j k : X) :
    actualOpenUnitIso_restrict (show T F i j k ≤ O F j ⊓ O F k from inf_le_right)
        (actualCanonicalAtlasTransition F j k) ≪≫
      actualOpenUnitIso_restrict (show T F i j k ≤ O F i ⊓ O F j from
        le_inf inf_le_left (inf_le_right.trans inf_le_left))
        (actualCanonicalAtlasTransition F i j) =
      actualOpenUnitIso_restrict (show T F i j k ≤ O F i ⊓ O F k from
        le_inf inf_le_left (inf_le_right.trans inf_le_right))
        (actualCanonicalAtlasTransition F i k) := by
  let hT : IsAffineOpen (T F i j k) := (F i).originalOpen_isAffine.inf
    ((F j).originalOpen_isAffine.inf (F k).originalOpen_isAffine)
  let h₁ : T F i j k ≤ O F i := inf_le_left
  let h₂ : T F i j k ≤ O F j := inf_le_right.trans inf_le_left
  let h₃ : T F i j k ≤ O F k := inf_le_right.trans inf_le_right
  let h₁₂ : T F i j k ≤ O F i ⊓ O F j := le_inf h₁ h₂
  let h₂₃ : T F i j k ≤ O F j ⊓ O F k := inf_le_right
  let h₁₃ : T F i j k ≤ O F i ⊓ O F k := le_inf h₁ h₃
  change actualOpenUnitIso_restrict h₂₃ (actualCanonicalAtlasTransition F j k) ≪≫
    actualOpenUnitIso_restrict h₁₂ (actualCanonicalAtlasTransition F i j) =
    actualOpenUnitIso_restrict h₁₃ (actualCanonicalAtlasTransition F i k)
  rw [actualCanonicalAtlasTransition_restrict_of_spec F j k hT h₂₃ (compat j k hT h₂₃),
    actualCanonicalAtlasTransition_restrict_of_spec F i j hT h₁₂ (compat i j hT h₁₂),
    actualCanonicalAtlasTransition_restrict_of_spec F i k hT h₁₃ (compat i k hT h₁₃)]
  exact actualCanonicalAtlasTransitionOn_trans F i j k hT h₁ h₂ h₃

/-- Each original frame domain trivializes the actual glued line by its
specified local unit frame. -/
def actualCanonicalAtlasLine_frame (compat : ActualCanonicalAtlasCompatible F) (i : X) :
    (actualCanonicalAtlasLine F).restrict (O F i).ι ≅
      SheafOfModules.unit (O F i).toScheme.ringCatSheaf := by
  let M := actualCanonicalAtlasLine F
  let e := actualZariskiLineOfUnitComparisons_frame (O F) (actualCanonicalAtlasTransition F)
    (transition_diag F) (transition_triple F compat) i
  let unitX := SheafOfModules.unit X.ringCatSheaf
  exact ((Scheme.Modules.overFunctorEquiv (O F i)).app M).symm ≪≫
    (Scheme.Modules.overEquiv (O F i)).functor.mapIso e ≪≫
    (Scheme.Modules.overFunctorEquiv (O F i)).app unitX ≪≫
    Scheme.Modules.restrictUnitIso (O F i).ι

/-- Genuine original atlas comparison gives the actual locally free line on
the original curve, with the specified frames at all its original points. -/
theorem actualCanonicalAtlasLine_locallyFree (compat : ActualCanonicalAtlasCompatible F) :
    (actualCanonicalAtlasLine F).IsLocallyFree :=
  actualZariskiLineOfUnitComparisons_locallyFree (O F) (actualCanonicalAtlasTransition F)
    (transition_diag F) (transition_triple F compat)
    (ActualRelativeCanonicalPointFrame.originalOpen_cover F)

end WP.AlgebraicGeometry.MarkedCurves
