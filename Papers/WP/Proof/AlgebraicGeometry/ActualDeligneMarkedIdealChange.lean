import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneMarkedIdealAtlas
import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneSectionTrivialization

/-! Cancellation of the regular Cartier generator in a common frame. -/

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

namespace Common

variable {c e : Chart F h} (m : c.Common e)


local notation "res" => openCoefficientRestriction

def ratio : Γ(F.prestable.curve,m.W.val)ˣ :=
  Coefficients.transition (opens F) (frames F) (i := index e) (j := index c)
    (show m.W.val ≤ e.U.val from m.right) (show m.W.val ≤ c.U.val from m.left)

theorem ratio_eq :
    res (show m.W.val ≤ e.U.val from m.right) (atMark e).a * (m.ratio).val =
      (m.u).val * res (show m.W.val ≤ c.U.val from m.left) (atMark c).a := by
  let W := m.W.val
  let k : W ≤ c.U.val := m.left
  let l : W ≤ e.U.val := m.right
  let s := (actualOpenFrameSections (atMark c).e k).symm 1
  have hs : actualOpenFrameSections (atMark c).e k s = 1 :=
    (actualOpenFrameSections (atMark c).e k).apply_symm_apply 1
  have he : actualOpenFrameSections (atMark e).e l s =
      m.ratio.val * actualOpenFrameSections (atMark c).e k s :=
    actualOpenFrameTransition_sections (opens F) (frames F)
      (i := index e) (j := index c) l k s
  have h₁ := ((atMark e).read W l s).symm.trans ((atMark c).read W k s)
  rw [he, hs, mul_one, mul_one, map_mul, map_mul, m.equation, mul_assoc, mul_assoc] at h₁
  exact e.smaller_regular m.right h₁

end Common

end Chart

end Fresh

end WP.AlgebraicGeometry.MarkedCurves.Deligne
