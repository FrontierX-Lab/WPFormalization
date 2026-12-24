import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneLocalForgetfulFormula
import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneLocalComplexLogPower

/-! Full existence on the stable retained locus for every local complex algebra. -/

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

variable {R : Type} [CommRing R] [IsLocalRing R] [Algebra ℂ R] {g n : ℕ}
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

theorem complex_surjective (hr : 2 < 2 * g + n) (d : ℕ) (hd : 2 ≤ d) :
    letI := c.algebra
    CoversJets (actualStablePowerPiece F d) (c.readJet d) :=
  Coefficients.coversJets (X := F.prestable.curve) (M := L (old F h)) (N := L F)
    O A P B ι (C (old F h)).covers (C F).covers F.prestable.projection
    c.hi c.hj c.t c.factor (last F) c.contains (fun U => inclusionLine_iso F h U.ι) d
    (RelativePower.complex_zero (old F h) (C (old F h)) hr d hd)

theorem complex_upgrade (x : Triple (old F h)) (hr : 2 < 2 * g + n) :
    Nonempty (c.Upgrade x) := by
  obtain ⟨a⟩ := c.extension_of_surjective x.two (c.complex_surjective hr 2 le_rfl)
  obtain ⟨b⟩ := c.extension_of_surjective x.three (c.complex_surjective hr 3 (by decide))
  obtain ⟨w⟩ := c.extension_of_surjective x.four (c.complex_surjective hr 4 (by decide))
  exact ⟨⟨a,b,w⟩⟩

end Chart

theorem complex_frame (hr : 2 < 2 * g + n) : Nonempty (Frame F h) := by
  obtain ⟨c⟩ := chart_exists F h
  obtain ⟨x⟩ := local_triple (old F h) hr
  obtain ⟨z⟩ := c.complex_upgrade x hr
  exact ⟨⟨c,x,z⟩⟩

end Fresh

end WP.AlgebraicGeometry.MarkedCurves.Deligne
