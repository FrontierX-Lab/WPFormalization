import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneAlongSectionTransport
import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneConormalTransportFactor

/-! The value of a generator of the logarithmic line in a marked frame. -/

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

open ConormalFrame

local notation "S" => Spec (CommRingCat.of R)
local notation "Ψ" => markedCotangent F (Fin.last n)
local notation "res" => openCoefficientRestriction

open Sections

def logRead : Γ((Scheme.Modules.pullback (last F)).obj (L F),⊤) ≃ R :=
  evaluate P B (C F).covers (last F) (Iso.refl _)
    (c.contains.ge.trans ((last F).preimage_mono c.hj))

def logGenerator : Γ(L F,c.U.val) :=
  (actualOpenFrameSections (B c.j) c.hj).symm 1

theorem logGenerator_read :
    send (last F) (𝟙 _) c.contains.ge c.logGenerator = c.logRead.symm 1 := by
  apply c.logRead.injective
  rw [Equiv.apply_symm_apply]
  unfold logRead
  rw [evaluate_image P B (C F).covers (last F) c.hj c.contains.ge c.logGenerator]
  unfold logGenerator
  rw [LinearEquiv.apply_symm_apply, map_one]

end Chart

end Fresh

end WP.AlgebraicGeometry.MarkedCurves.Deligne
