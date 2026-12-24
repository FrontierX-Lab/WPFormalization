import Papers.WP.Proof.AlgebraicGeometry.ActualRationalStableMarkedEffectivity

/-! The original ordered sections agree on the overlap when the given
marked transition has the same projection to the recovered total curve. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves

/-- Agreement over the recovered total curve implies agreement on
each of the actual ordered sections. -/
theorem cartesianMarks_compatible_of_totalCechProjection
    {V T Z X : Scheme.{0}} {n : ℕ}
    (q : Z ⟶ T) (l r : V ⟶ T) (b : Z ⟶ X)
    (m : Fin n → (T ⟶ Z)) (hm : ∀ i, m i ≫ q = 𝟙 T)
    (a : MarkedFamilyIso (pullback.snd q l) (pullback.snd q r)
      (cartesianMarks q l m hm) (cartesianMarks q r m hm))
    (h : a.iso.hom ≫ pullback.fst q r ≫ b = pullback.fst q l ≫ b) (i : Fin n) :
    l ≫ m i ≫ b = r ≫ m i ≫ b := by
  let c := cartesianMarks q l m hm i
  calc
    l ≫ m i ≫ b = c ≫ pullback.fst q l ≫ b :=
      (cartesianMarks_fst_assoc q l m hm i b).symm
    _ = c ≫ a.iso.hom ≫ pullback.fst q r ≫ b :=
      congrArg (fun k => c ≫ k) h.symm
    _ = cartesianMarks q r m hm i ≫ pullback.fst q r ≫ b := by
      rw [← Category.assoc c, a.marks i]
    _ = r ≫ m i ≫ b := cartesianMarks_fst_assoc q r m hm i b

variable {S T X : Scheme.{0}} {g n : ℕ} (p : X ⟶ S) (u : T ⟶ S)
  (G : StableMarkedCurveFamily T g n) (e : G.prestable.curve ≅ pullback p u)

local notation "leftLeg" => pullback.fst u u
local notation "rightLeg" => pullback.snd u u
local notation "projection" => G.prestable.projection
local notation "toTotal" => (e.hom ≫ pullback.fst p u)

set_option maxRecDepth 7000 in
set_option maxHeartbeats 450000 in
-- The transition compares two actual Cartesian stable families.
/-- If the unmarked total curve is recovered compatibly with the given
marked overlap transition, its original ordered sections and stability descend. -/
theorem exists_original_stableMarkedFamily_of_fppf_totalCechRecovery
    (qS : S ⟶ Spec (CommRingCat.of ℚ)) [Surjective u] [Flat u]
    [LocallyOfFinitePresentation u]
    (a : cartesianStableFamily G leftLeg ≅ cartesianStableFamily G rightLeg)
    (he : e.hom ≫ pullback.snd p u = projection)
    (h : a.hom.iso.hom ≫ pullback.fst projection rightLeg ≫ toTotal =
      pullback.fst projection leftLeg ≫ toTotal) :
    ∃ (F : StableMarkedCurveFamily S g n) (hX : F.prestable.curve = X),
      F.prestable.projection = eqToHom hX ≫ p ∧ Nonempty (cartesianStableFamily F u ≅ G) := by
  apply exists_original_stableMarkedFamily_of_fppf_scheme_recovery qS p u G e he
  intro i
  simpa only [Category.assoc] using cartesianMarks_compatible_of_totalCechProjection
    projection leftLeg rightLeg toTotal G.prestable.marks G.prestable.section_eq a.hom h i

end WP.AlgebraicGeometry.MarkedCurves
