import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneMarkedFrameCoefficient
import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneFreshTripleTransition
import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneFreshResidueUnit

/-! Residue normalization removes the square factor from the determinant comparison. -/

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

variable (e : Chart F h)

local notation "res" => openCoefficientRestriction

def scale : Rˣ :=
  markScale P B (C F).covers (last F) (residueUnit F h)
    (c.contains.ge.trans ((last F).preimage_mono c.hj))

namespace Common

variable {c e} (m : c.Common e)

theorem scale_eq : e.scale = m.q * c.scale :=
  markScale_change P B (C F).covers (last F) (residueUnit F h)
    m.target.hj ((show m.W.val ≤ c.U.val from m.left).trans c.hj) m.contained.ge

end Common

namespace Upgrade

variable {c e} {x y : Triple (old F h)} (z : c.Upgrade x) (v : e.Upgrade y)

theorem normalized [Nontrivial R] (m : c.Common e) :
    z.triple.transition v.triple (Iso.refl F) * c.scale ^ 2 * (e.scale ^ 2)⁻¹ =
      x.transition y (Iso.refl (old F h)) * m.p := by
  rw [z.transition v m, m.scale_eq, mul_pow]
  apply mul_inv_eq_iff_eq_mul.mpr
  ac_rfl

end Upgrade

end Chart

end Fresh

end WP.AlgebraicGeometry.MarkedCurves.Deligne
