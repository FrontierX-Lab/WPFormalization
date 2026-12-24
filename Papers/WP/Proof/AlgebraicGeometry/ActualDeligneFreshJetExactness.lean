import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneFreshJetVanishing
import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneJetExactness

/-! Exactness at the added mark and lifting every jet on a characteristic-zero fibre. -/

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

variable {R : Type} [CommRing R] {g n : ℕ}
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


theorem recovers (d : ℕ) :
    letI := c.algebra
    Recovers (actualStablePowerPiece (old F h) d) (actualStablePowerPiece F d)
      (extend F h) (c.readJet d) :=
  Coefficients.recovers (X := F.prestable.curve) (M := L (old F h)) (N := L F)
    O A P B ι (C (old F h)).covers (C F).covers F.prestable.projection
    c.hi c.hj c.t c.factor (last F) c.contains (fun U => inclusionLine_iso F h U.ι) d

theorem exact_iff (d : ℕ) (y : ringOf F)
    (hy : y ∈ actualStablePowerPiece F d) :
    c.readJet d y = 0 ↔ ∃ x ∈ actualStablePowerPiece (old F h) d, extend F h x = y := by
  refine ⟨c.recovers d y hy, ?_⟩
  rintro ⟨x,hx,rfl⟩
  exact c.vanishing d hx

end Chart

end Fresh

namespace Fresh

variable {R : Type} [Field R] [CharZero R] {g n : ℕ}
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

theorem coversJets (hr : 2 < 2 * g + n) (d : ℕ) (hd : 2 ≤ d) :
    letI := c.algebra
    CoversJets (actualStablePowerPiece F d) (c.readJet d) :=
  Coefficients.coversJets (X := F.prestable.curve) (M := L (old F h)) (N := L F)
    O A P B ι (C (old F h)).covers (C F).covers F.prestable.projection
    c.hi c.hj c.t c.factor (last F) c.contains (fun U => inclusionLine_iso F h U.ι) d
    (actualStableLogarithmicUniformNativeH1_zero_of_field (old F h) (C (old F h)) hr d hd)

end Chart

end Fresh

end WP.AlgebraicGeometry.MarkedCurves.Deligne
