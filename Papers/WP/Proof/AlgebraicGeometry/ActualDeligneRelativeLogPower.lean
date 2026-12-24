import Papers.WP.Proof.AlgebraicGeometry.ActualDelignePowerCohomology
import Papers.WP.Proof.AlgebraicGeometry.ActualGroundNativeH1FiniteLineDescent

/-! Taking an actual logarithmic power through a finite line cover. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves.Deligne

open WP.Geometry.RelativeP1 WP.AlgebraicGeometry.AffineH1
open scoped WP.Geometry.RelativeP1

namespace RelativePower

variable {R T : Type} [CommRing R] [CommRing T] {g n : ℕ}
    (F : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g n)
    (A : ActualStableLogarithmicFiniteFramesArbitraryBase F)

abbrev q := F.prestable.projection
abbrev O (i : Fin A.size) := (A.opens i).val
abbrev L := actualStableCanonicalLogarithmicLine_arbitraryBase F
abbrev power (d : ℕ) := Coefficients.powers (O F A) A.frame d

def comparison (b : Spec (CommRingCat.of T) ⟶ Spec (CommRingCat.of R)) (d : ℕ) :
    (Scheme.Modules.pullback (pullback.fst (q F) b)).obj (power F A d) ≅
      power (cartesianStableFamily F b) (actualStableLogarithmicFramesOfBaseChange F A b) d :=
  let v := pullback.fst (q F) b
  let V := fun i => v ⁻¹ᵁ O F A i
  actualZariskiLinePower_pullbackIso (O F A) A.frame v A.covers d ≪≫
    eqToIso (congrArg (fun w => actualZariskiGluedLine V (fun i j => w i j ^ d))
      (actualStableLogarithmicFramesOfBaseChange_transition F A b).symm)

theorem locallyFree (d : ℕ) : (power F A d).IsLocallyFree :=
  actualZariskiLinePower_locallyFree (O F A) A.frame A.covers d

set_option maxHeartbeats 1600000 in
-- Keep both pullback comparisons and the closed-fibre native cohomology on their actual rings.
theorem zero_of_cover [IsLocalRing T] [Algebra R T] [Module.FaithfullyFlat R T]
    [CharZero (IsLocalRing.ResidueField T)] {ρ : Polynomial ℚ →+* T}
    (f : pullback (q F) (Spec.algebraMap R T) ⟶ Line ℚ T ρ)
    [IsFinite f] (hf : f ≫ toBase ℚ T ρ = pullback.snd (q F) (Spec.algebraMap R T))
    (hr : 2 < 2 * g + n) (d : ℕ) (hd : 2 ≤ d) :
    Subsingleton (actualNativeAffineModuleCohomology (q F) (power F A d) 1) := by
  let : IsProper (q F) := F.prestable.proper
  let b := Spec.algebraMap R T
  let G := cartesianStableFamily F b
  let B := actualStableLogarithmicFramesOfBaseChange F A b
  let t := Spec.algebraMap T (IsLocalRing.ResidueField T)
  let H := cartesianStableFamily G t
  let C := actualStableLogarithmicFramesOfBaseChange G B t
  let _ := locallyFree F A d
  let _ := locallyFree G B d
  let _ := locallyFree H C d
  exact actualGroundNativeH1_zero_of_faithfullyFlat_finiteRelativeLine
    (IsPullback.of_hasPullback (q F) b) f hf (power F A d) (power G B d)
    (comparison F A b d) (O G B) (actualFramedLinePower_overFrame (L G) (O G B) B.frame d)
    B.covers (IsPullback.of_hasPullback (q G) t) (power H C d) (comparison G B t d)
    (actualStableLogarithmicUniformNativeH1_zero_of_field H C hr d hd)

end RelativePower

end WP.AlgebraicGeometry.MarkedCurves.Deligne
