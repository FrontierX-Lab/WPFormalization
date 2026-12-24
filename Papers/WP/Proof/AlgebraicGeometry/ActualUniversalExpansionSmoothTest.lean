import Papers.WP.Proof.AlgebraicGeometry.ActualUniversalExpansionSmoothSectionIso
import Papers.WP.Proof.AlgebraicGeometry.ActualForgetOnlyMarkCanonicalIsomorphismTest

/-! A test landing in the smooth locus of the given section inverts both contractions. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves

variable {S T : Scheme.{0}} [IsLocallyNoetherian S] [S.IsSeparated] {g : ℕ}
    (ground : S ⟶ Spec (CommRingCat.of ℂ)) (F : StableMarkedCurveFamily S g 0)
    (s : S ⟶ F.prestable.curve) (h : 2 < 2 * g) (y : T ⟶ S)

private abbrev X := actualMarkedFamilyOfUniversalSection F s
private abbrev r := (X F s).prestable.projection
private abbrev u := F.prestable.projection
private abbrev w := (y ≫ s) ≫ u F
private abbrev z := stableUnpointedUniversalDiagonalProj_toNewPoint F

private def fibreMap : pullback (r F s) y ⟶ pullback (u F) (w F s y) :=
  (iteratedPullbackIso (z F) s y).hom ≫ actualUniversalSectionContraction F (y ≫ s)

private theorem fibreMap_fst :
    fibreMap F s y ≫ pullback.fst (u F) (w F s y) =
      pullback.fst (r F s) y ≫ actualUniversalExpansionToOriginal F s := by
  unfold fibreMap actualUniversalExpansionToOriginal actualUniversalSectionContraction
  simp only [Category.assoc, iteratedPullbackIso_fst,
    actualPullbackUniversalSectionContraction_fst_assoc, iteratedPullbackIso_fst_assoc]
  rfl

private theorem fibreMap_snd :
    fibreMap F s y ≫ pullback.snd (u F) (w F s y) = pullback.snd (r F s) y := by
  unfold fibreMap actualUniversalSectionContraction
  rw [Category.assoc, Category.assoc, iteratedPullbackIso_snd,
    actualPullbackUniversalSectionContraction_snd]
  exact iteratedPullbackIso_snd (z F) s y

variable (hy : ∀ t, (y ≫ s) t ∈ stableUnpointedSmoothOpen F)

include hy in
private theorem fibreMap_iso : IsIso (fibreMap F s y) := by
  obtain ⟨a, ⟨ha, _⟩, _⟩ := stableUnpointedSmoothMark_factors F (w F s y) (y ≫ s) rfl hy
  let _ : IsIso (actualPullbackUniversalSectionContraction F (y ≫ s)) := by
    rw [← ha]
    exact actualPullbackUniversalSectionContraction_smoothLift_isIso F a
  unfold fibreMap actualUniversalSectionContraction
  infer_instance

include hy in
/-- Equality on the original curve detects equality of lifts over any smooth choice. -/
theorem actualUniversalExpansion_smoothTest_injective
    (a b : T ⟶ (X F s).prestable.curve) (ha : a ≫ r F s = y) (hb : b ≫ r F s = y)
    (he : a ≫ actualUniversalExpansionToOriginal F s =
      b ≫ actualUniversalExpansionToOriginal F s) : a = b := by
  let _ : IsIso (fibreMap F s y) := fibreMap_iso F s y hy
  let v := pullback.lift a (𝟙 T) (ha.trans (Category.id_comp y).symm)
  let t := pullback.lift b (𝟙 T) (hb.trans (Category.id_comp y).symm)
  have hv : v = t := by
    apply (cancel_mono (fibreMap F s y)).mp
    apply pullback.hom_ext
    · rw [Category.assoc, Category.assoc, fibreMap_fst, ← Category.assoc, ← Category.assoc t]
      simpa only [v, t, pullback.lift_fst] using he
    · rw [Category.assoc, Category.assoc, fibreMap_snd]
      simp only [v, t, pullback.lift_snd]
  simpa only [v, t, pullback.lift_fst] using
    congrArg (fun k => k ≫ pullback.fst (r F s) y) hv

private abbrev empty {A B : Scheme.{0}} (_ : A ⟶ B) : Fin 0 → (B ⟶ A) := Fin.elim0

set_option maxRecDepth 5600 in
set_option maxHeartbeats 4000000 in
-- Transport automorphisms across the two actual iterated pullbacks.
include hy in
/-- Stabilization also leaves the test unchanged whenever the chosen point is smooth. -/
theorem actualUniversalExpansion_smoothTest_stable [IsLocallyNoetherian T] :
    IsIso (actualForgetOnlyMarkPulledComparison ground (X F s) h y) := by
  apply (actualForgetOnlyMarkPulledComparison_isIso_iff ground (X F s) h y).mpr
  intro K _ _ f
  let _ : IsIso (fibreMap F s y) := fibreMap_iso F s y hy
  let G := (cartesianStableFamily F (w F s y)).prestable
  let p := pullback.snd (r F s) y
  let M : MarkedFamilyIso p G.projection (empty p) G.marks :=
    ⟨asIso (fibreMap F s y), fibreMap_snd F s y, fun i => Fin.elim0 i⟩
  let e := M.cartesian f (fun i => Fin.elim0 i) G.section_eq
  let p' := pullback.snd p f
  let q' := pullback.snd G.projection f
  let A := fibreMarks G f
  let B : MarkedFamilyIso p' q' (empty p') A := ⟨e.iso, e.hom_over, fun i => Fin.elim0 i⟩
  let _ : Finite (MarkedFamilyIso q' q' A A) := (cartesianStableFamily F (w F s y)).stable K f
  exact Finite.of_injective B.automorphismEquiv B.automorphismEquiv.injective

end WP.AlgebraicGeometry.MarkedCurves
