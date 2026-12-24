import Papers.WP.Proof.AlgebraicGeometry.ActualZariskiGluedLineReadout

/-! Glue an actual family of compatible unit-sheaf comparisons on genuine
Zariski intersections and recover the same coefficients on each subopen. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite

namespace WP.AlgebraicGeometry

variable {X : Scheme.{0}} {ι : Type} (O : ι → X.Opens)

private abbrev unitOver (U : X.Opens) := SheafOfModules.unit (X.ringCatSheaf.over U)
private abbrev res {U V : X.Opens} (h : V ≤ U) : Γ(X, U) ⟶ Γ(X, V) :=
  X.presheaf.map (homOfLE h).op
private abbrev T (i j k : ι) := O i ⊓ (O j ⊓ O k)
private theorem t₁₂ (i j k : ι) : T O i j k ≤ O i ⊓ O j :=
  le_inf inf_le_left (inf_le_right.trans inf_le_left)
private theorem t₂₃ (i j k : ι) : T O i j k ≤ O j ⊓ O k := inf_le_right
private theorem t₁₃ (i j k : ι) : T O i j k ≤ O i ⊓ O k :=
  le_inf inf_le_left (inf_le_right.trans inf_le_right)

variable (C : ∀ i j, unitOver (O i ⊓ O j) ≅ unitOver (O i ⊓ O j))

private abbrev coeff (i j : ι) : Γ(X, O i ⊓ O j) := actualOpenUnitIsoCoefficient (C i j)

variable
  (diag : ∀ i, actualOpenUnitIso_restrict (show O i ≤ O i ⊓ O i from le_inf le_rfl le_rfl)
    (C i i) = Iso.refl _)
  (triple : ∀ i j k,
    actualOpenUnitIso_restrict (t₂₃ O i j k) (C j k) ≪≫
      actualOpenUnitIso_restrict (t₁₂ O i j k) (C i j) =
      actualOpenUnitIso_restrict (t₁₃ O i j k) (C i k))

include diag in
private theorem coeff_diag (i : ι) :
    res (show O i ≤ O i ⊓ O i from le_inf le_rfl le_rfl) (coeff O C i i) = 1 := by
  rw [← actualOpenUnitIsoCoefficient_restrict, diag, actualOpenUnitIsoCoefficient_refl]
  rfl

include triple in
private theorem coeff_triple (i j k : ι) :
    res (t₁₂ O i j k) (coeff O C i j) * res (t₂₃ O i j k) (coeff O C j k) =
      res (t₁₃ O i j k) (coeff O C i k) := by
  rw [mul_comm]
  exact actualOpenUnitIsoCoefficient_cocycle _ _ _ _ _ _ (triple i j k)

/-- The original section comparisons give an actual sheaf on the whole
original scheme. -/
def actualZariskiLineOfUnitComparisons : X.Modules := actualZariskiGluedLine O (coeff O C)

/-- Each original open canonically recovers the chosen unit frame. -/
def actualZariskiLineOfUnitComparisons_frame (i : ι) :
    (actualZariskiLineOfUnitComparisons O C).over (O i) ≅ unitOver (O i) :=
  actualZariskiGluedLine_overFrame O (coeff O C) (coeff_diag O C diag)
    (coeff_triple O C triple) i

include diag triple in
/-- On every original subopen of an overlap, the reconstructed coefficient
of the two chart frames is the supplied actual comparison coefficient. -/
theorem actualZariskiLineOfUnitComparisons_frameCoefficient {V : X.Opens} {i j : ι}
    (hi : V ≤ O i) (hj : V ≤ O j) :
    (actualOpenUnitIsoCoefficient
      ((actualOpenFrame_restrict hj
        (actualZariskiLineOfUnitComparisons_frame O C diag triple j)).symm ≪≫
        actualOpenFrame_restrict hi (actualZariskiLineOfUnitComparisons_frame O C diag triple i)) :
      Γ(X, V)) = (actualOpenUnitIsoCoefficient
        (actualOpenUnitIso_restrict (le_inf hi hj) (C i j)) : Γ(X, V)) := by
  rw [actualOpenUnitIsoCoefficient_restrict]
  exact actualZariskiGluedLine_frameComparisonCoefficient O _ (coeff_diag O C diag)
    (coeff_triple O C triple) hi hj

include diag triple in
/-- The actual glued module is locally free of rank one as witnessed by
its unit frames on the original cover. -/
theorem actualZariskiLineOfUnitComparisons_locallyFree (hcover : iSup O = ⊤) :
    (actualZariskiLineOfUnitComparisons O C).IsLocallyFree :=
  actualZariskiGluedLine_locallyFree O _ (coeff_diag O C diag) (coeff_triple O C triple) hcover

end WP.AlgebraicGeometry
