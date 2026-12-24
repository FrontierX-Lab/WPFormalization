import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneRetainedGeometric

/-! Descent of retained logarithmic cohomology from geometric fibres. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

namespace WP.AlgebraicGeometry.MarkedCurves.Deligne.Retained

open WP.Geometry.Prestable WP.Geometry.SectionConormal WP.Geometry.ModuleHomSheaf
open WP.Geometry.ModuleHomSheaf.UnitPullback WP.Geometry.ModuleHomSheaf.Pullback
open WP.Geometry.NonzeroProjectiveLine WP.Geometry.ProjectiveNodeComponents
open WP.Geometry.ProjectiveLineSpecialPoints WP.AlgebraicGeometry.CurveGenus

local notation:max "pt " R:max => Spec (CommRingCat.of R)


open WP.Geometry.GroundSections WP.AlgebraicGeometry.AffineH1
open WP.AlgebraicGeometry.ProjectiveH1 WP.Geometry.ModuleHomSheaf.Gluing


open PrestableLog
variable {K : Type} [Field K] [CharZero K] {g m : ℕ}
  (F : StableMarkedCurveFamily (pt K) g (m + 1))
  (k : Fin (m + 1)) (A : LogarithmicFiniteFrames (omitMark F k))

private abbrev q := F.prestable.projection
private abbrev X := F.prestable.curve
private abbrev O (i : Fin A.size) := (A.opens i).val
private abbrev u (i j : Fin A.size) : Γ(X F, O F k A i ⊓ O F k A j) :=
  (actualOpenFrameTransition (O F k A) A.frame i j).val
private abbrev Power (d : ℕ) := actualZariskiGluedLine (O F k A) (fun i j => u F k A i j ^ d)

set_option maxHeartbeats 2350000 in
-- Compare the inherited original logarithmic frames through the algebraic closure square.
/-- The same fixed lower bound gives exactness over the original field. -/
theorem retained_positive_exact
    (hRange : 2 < 2 * g + m) (d : ℕ) (hd : 2 ≤ d) :
    actualOrderedCechPositiveExact (actualFiniteOrderedCechComplex
      ((affineGroundModuleSheafFunctor (q F)).obj (Power F k A d)) (O F k A)) := by
  let C := AlgebraicClosure K
  let b := Spec.map (CommRingCat.ofHom (algebraMap K C))
  let G := cartesianStableFamily F b
  let D := changeFrames (omitMark F k) A b
  let : IsProper (q F) := F.prestable.proper
  let : (X F).IsSeparated := ⟨by rw [← terminal.comp_from (q F)]; infer_instance⟩
  apply actualRankOnePowerSections_orderedCech_positiveExact_of_faithfullyFlat
    (IsPullback.of_hasPullback (q F) b) (O F k A) A.frame d A.covers
    (fun i => (A.opens i).property)
  let f := pullback.fst (q F) b
  let V := fun i => f ⁻¹ᵁ O F k A i
  change actualOrderedCechPositiveExact (actualFiniteOrderedCechComplex
    ((affineGroundModuleSheafFunctor G.prestable.projection).obj
      (actualZariskiGluedLine V (fun i j =>
        actualZariskiGluedLine_restrictTransition (O F k A) (u F k A) f i j ^ d))) V)
  have he : u G k D = actualZariskiGluedLine_restrictTransition (O F k A) (u F k A) f :=
    changeFrames_transition (omitMark F k) A b
  erw [← he]
  exact (native_zero_geometric G k D hRange d hd).2

/-- Degree two is a uniform bound for retained logarithmic native H¹
over every characteristic-zero field. -/
theorem native_zero_field
    (hRange : 2 < 2 * g + m) (d : ℕ) (hd : 2 ≤ d) :
    Subsingleton (actualNativeAffineModuleCohomology (q F) (Power F k A d) 1) := by
  let _ : (Power F k A d).IsLocallyFree :=
    actualZariskiLinePower_locallyFree (O F k A) A.frame A.covers d
  exact actualGroundAffineOrderedCechNativeH1_zero_of_positiveExact (q F) (Power F k A d)
    (O F k A) A.covers (fun i => (A.opens i).property)
    (retained_positive_exact F k A hRange d hd)

end WP.AlgebraicGeometry.MarkedCurves.Deligne.Retained
