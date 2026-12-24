import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneFreshAdaptedBasis
import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneLocalLogPower

/-! Prescribed jets and adapted actual sections over any local Noetherian rational base. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves.Deligne

open WP.Geometry.Prestable WP.Geometry.SectionConormal
open AlgebraicGeometry.Scheme.IdealSheafData
open TopologicalSpace

open WP.Geometry.ModuleHomSheaf WP.Geometry.ModuleHomSheaf.Pullback
open WP.Geometry.ModuleHomSheaf.UnitPullback

namespace Fresh

variable {R : Type} [CommRing R] [IsLocalRing R] [IsNoetherianRing R] [Algebra ℚ R] {g n : ℕ}
    (F : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g (n + 1))
    (h : HasFiniteGeometricAutomorphisms (actualPrestableSelectedMarks Fin.castSuccEmb F))

local notation "L" => actualStableCanonicalLogarithmicLine_arbitraryBase
local notation "K" => actualStableCanonicalModuleLine_arbitraryBase

open WP.AlgebraicGeometry.CurveGenus
open ArbitraryLogarithmic Coefficients

local notation "C" => actualStableLogarithmicFiniteFrames_arbitraryBase

local notation "O" => coverOf (old F h)
local notation "P" => coverOf F
local notation "A" => ActualStableLogarithmicFiniteFramesArbitraryBase.frame (C (old F h))
local notation "B" => ActualStableLogarithmicFiniteFramesArbitraryBase.frame (C F)
local notation "ι" => inclusionLine F h

namespace Chart

variable {F h} (c : Chart F h)

local notation "V" => Subtype.val (Chart.U c)


theorem local_surjective (hr : 2 < 2 * g + n) (d : ℕ) (hd : 2 ≤ d) :
    letI := c.algebra
    CoversJets (actualStablePowerPiece F d) (c.readJet d) :=
  Coefficients.coversJets (X := F.prestable.curve) (M := L (old F h)) (N := L F)
    O A P B ι (C (old F h)).covers (C F).covers F.prestable.projection
    c.hi c.hj c.t c.factor (last F) c.contains (fun U => inclusionLine_iso F h U.ι) d
    (RelativePower.native_zero (old F h) (C (old F h)) hr d hd)

theorem extension (hr : 2 < 2 * g + n) {d r : ℕ} (hd : 2 ≤ d)
    (x : SectionBasis (old F h) d r) :
    Nonempty (c.Extension x) :=
  c.extension_of_surjective x (c.local_surjective hr d hd)

end Chart

theorem exists_adapted (hr : 2 < 2 * g + n) {d r : ℕ} (hd : 2 ≤ d)
    (x : SectionBasis (old F h) d r) :
    ∃ c : Chart F h, Nonempty (c.Extension x) := by
  obtain ⟨c⟩ := chart_exists F h
  exact ⟨c,c.extension hr hd x⟩

end Fresh

end WP.AlgebraicGeometry.MarkedCurves.Deligne
