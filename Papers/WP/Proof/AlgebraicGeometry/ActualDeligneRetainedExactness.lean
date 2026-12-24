import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneRetainedSectionAlgebra

/-! Omitting any mark gives the kernel of a surjective jet evaluation. -/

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

open Scheme.IdealSheafData
open Opposite WP.Geometry.ModuleHomSheaf.LineFrame WP.Geometry.OriginalMarkedCartier
open WP.Geometry.SectionConormal.Comparison

variable {R : Type} [CommRing R] {g n : ℕ} (F : StableMarkedCurveFamily (pt R) g (n + 1))
    (k : Fin (n + 1))

local notation "Y" => Relative.retained F k
local notation "L" => actualStableCanonicalLogarithmicLine_arbitraryBase F

open ArbitraryLogarithmic Coefficients
local notation "O" => Relative.O F k (logarithmicFiniteFrames Y)
local notation "P" => Fresh.coverOf F
local notation "A" => LogarithmicFiniteFrames.frame (logarithmicFiniteFrames Y)
local notation "B" => ActualStableLogarithmicFiniteFramesArbitraryBase.frame
  (actualStableLogarithmicFiniteFrames_arbitraryBase F)
local notation "ι" => inclusionLine F k

namespace Chart

variable {F k} (c : Chart F k)

theorem kills (d : ℕ) :
    letI := c.algebra
    Kills (retainedPower F k d) (extend F k) (c.readJet d) :=
  Coefficients.kills (X := F.prestable.curve) (M := canonicalLogarithmicLine Y) (N := L)
    O A P B ι (logarithmicFiniteFrames Y).covers
    (actualStableLogarithmicFiniteFrames_arbitraryBase F).covers F.prestable.projection
    c.hi c.hj c.t c.factor d

theorem vanishing (d : ℕ) {x : retainedRing F k}
    (hx : x ∈ retainedPower F k d) :
    c.readJet d (extend F k x) = 0 :=
  c.kills d x hx

theorem recovers (d : ℕ) :
    letI := c.algebra
    Recovers (retainedPower F k d) (actualStablePowerPiece F d)
      (extend F k) (c.readJet d) :=
  Coefficients.recovers (X := F.prestable.curve) (M := canonicalLogarithmicLine Y) (N := L)
    O A P B ι (logarithmicFiniteFrames Y).covers
    (actualStableLogarithmicFiniteFrames_arbitraryBase F).covers F.prestable.projection
    c.hi c.hj c.t c.factor (sectionAt F k) c.contains (fun U => inclusionLine_iso F k U.ι) d

theorem exact_iff (d : ℕ) (y : ringOf F)
    (hy : y ∈ actualStablePowerPiece F d) :
    c.readJet d y = 0 ↔ ∃ x ∈ retainedPower F k d, extend F k x = y := by
  refine ⟨c.recovers d y hy, ?_⟩
  rintro ⟨x,hx,rfl⟩
  exact c.vanishing d hx

theorem coversJets [IsLocalRing R] [IsNoetherianRing R] [Algebra ℚ R]
    (hr : 2 < 2 * g + n) (d : ℕ) (hd : 2 ≤ d) :
    letI := c.algebra
    CoversJets (actualStablePowerPiece F d) (c.readJet d) :=
  Coefficients.coversJets (X := F.prestable.curve) (M := canonicalLogarithmicLine Y) (N := L)
    O A P B ι (logarithmicFiniteFrames Y).covers
    (actualStableLogarithmicFiniteFrames_arbitraryBase F).covers F.prestable.projection
    c.hi c.hj c.t c.factor (sectionAt F k) c.contains (fun U => inclusionLine_iso F k U.ι) d
    (Relative.native_zero F k (logarithmicFiniteFrames Y) hr d hd)

end Chart

end WP.AlgebraicGeometry.MarkedCurves.Deligne.Retained
