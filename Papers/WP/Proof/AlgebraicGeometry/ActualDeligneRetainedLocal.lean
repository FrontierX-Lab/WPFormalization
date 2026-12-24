import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneRetainedField
import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneLocalLogPower

/-! Relative H¹ after omitting a mark over a local rational algebra. -/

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

open WP.Geometry.RelativeP1
open scoped WP.Geometry.RelativeP1
namespace Relative

variable {R T : Type} [CommRing R] [CommRing T] {g n : ℕ}
    (F : StableMarkedCurveFamily (pt R) g (n + 1)) (k : Fin (n + 1))

abbrev retained := actualPrestableSelectedMarks k.succAboveEmb F

variable (A : LogarithmicFiniteFrames (retained F k))

abbrev q := F.prestable.projection
abbrev O (i : Fin A.size) := (A.opens i).val
abbrev L := canonicalLogarithmicLine (retained F k)
abbrev power (d : ℕ) := Coefficients.powers (O F k A) A.frame d

def comparison (b : Spec (CommRingCat.of T) ⟶ Spec (CommRingCat.of R)) (d : ℕ) :
    (Scheme.Modules.pullback (pullback.fst (q F) b)).obj (power F k A d) ≅
      power (cartesianStableFamily F b) k (changeFrames (retained F k) A b) d :=
  let v := pullback.fst (q F) b
  let V := fun i => v ⁻¹ᵁ O F k A i
  actualZariskiLinePower_pullbackIso (O F k A) A.frame v A.covers d ≪≫
    eqToIso (congrArg (fun w => actualZariskiGluedLine V (fun i j => w i j ^ d))
      (changeFrames_transition (retained F k) A b).symm)

theorem locallyFree (d : ℕ) : (power F k A d).IsLocallyFree :=
  actualZariskiLinePower_locallyFree (O F k A) A.frame A.covers d

set_option maxHeartbeats 1600000 in
-- Keep both pullback comparisons and the closed-fibre native cohomology on their actual rings.
theorem zero_of_cover [IsLocalRing T] [Algebra R T] [Module.FaithfullyFlat R T]
    [CharZero (IsLocalRing.ResidueField T)] {ρ : Polynomial ℚ →+* T}
    (f : pullback (q F) (Spec.algebraMap R T) ⟶ Line ℚ T ρ)
    [IsFinite f] (hf : f ≫ toBase ℚ T ρ = pullback.snd (q F) (Spec.algebraMap R T))
    (hr : 2 < 2 * g + n) (d : ℕ) (hd : 2 ≤ d) :
    Subsingleton (actualNativeAffineModuleCohomology (q F) (power F k A d) 1) := by
  let : IsProper (q F) := F.prestable.proper
  let b := Spec.algebraMap R T
  let G := cartesianStableFamily F b
  let B := changeFrames (retained F k) A b
  let t := Spec.algebraMap T (IsLocalRing.ResidueField T)
  let H := cartesianStableFamily G t
  let C := changeFrames (retained G k) B t
  let _ := locallyFree F k A d
  let _ := locallyFree G k B d
  let _ := locallyFree H k C d
  exact actualGroundNativeH1_zero_of_faithfullyFlat_finiteRelativeLine
    (IsPullback.of_hasPullback (q F) b) f hf (power F k A d) (power G k B d)
    (comparison F k A b d) (O G k B) (actualFramedLinePower_overFrame (L G k) (O G k B) B.frame d)
    B.covers (IsPullback.of_hasPullback (q G) t) (power H k C d) (comparison G k B t d)
    (native_zero_field H k C hr d hd)

theorem native_zero [IsLocalRing R] [IsNoetherianRing R] [Algebra ℚ R]
    (hr : 2 < 2 * g + n) (d : ℕ) (hd : 2 ≤ d) :
    Subsingleton (actualNativeAffineModuleCohomology (q F) (power F k A d) 1) := by
  obtain ⟨T,hT,b,_,hFlat,f,hFinite,hf⟩ := exists_actualStableFiniteLine_after_localCover F
  let ρ := (((Spec.preimage b).hom.comp (algebraMap ℚ R)).comp
    (Polynomial.evalRingHom (0 : ℚ)))
  let _ : IsLocalRing T := hT
  let _ : Algebra R T := (Spec.preimage b).hom.toAlgebra
  let _ : Module.FaithfullyFlat R T := hFlat
  have hb : Spec.algebraMap R T = b := Spec.map_preimage b
  let _ : CharZero (IsLocalRing.ResidueField T) :=
    charZero_of_injective_ringHom (((algebraMap T (IsLocalRing.ResidueField T)).comp
      (algebraMap R T)).comp (algebraMap ℚ R)).injective
  have hp : ∃ e : pullback (q F) (Spec.algebraMap R T) ⟶ Line ℚ T ρ,
      IsFinite e ∧ e ≫ toBase ℚ T ρ = pullback.snd (q F) (Spec.algebraMap R T) := by
    rw [hb]
    exact ⟨f,hFinite,hf⟩
  obtain ⟨e,he,he'⟩ := hp
  exact zero_of_cover F k A e he' hr d hd

end Relative

end WP.AlgebraicGeometry.MarkedCurves.Deligne.Retained
