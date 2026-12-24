import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneFreshOverlapAdapted
import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneFreshLocalExtension

/-! The change in the second determinant difference on real marked overlaps. -/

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

variable (x : Triple (old F h))

structure Upgrade where
  two : c.Extension x.two
  three : c.Extension x.three
  four : c.Extension x.four

theorem upgrade [IsLocalRing R] [IsNoetherianRing R] [Algebra ℚ R] (hr : 2 < 2 * g + n) :
    Nonempty (c.Upgrade x) := by
  obtain ⟨a⟩ := c.extension hr (by decide) x.two
  obtain ⟨b⟩ := c.extension hr (by decide) x.three
  obtain ⟨w⟩ := c.extension hr (by decide) x.four
  exact ⟨⟨a,b,w⟩⟩

namespace Upgrade

variable {c x} (z : c.Upgrade x)

def triple : Triple F where
  dim₂ := x.dim₂ + 2
  dim₃ := x.dim₃ + 3
  dim₄ := x.dim₄ + 4
  two := z.two.frame
  three := z.three.frame
  four := z.four.frame

variable {e : Chart F h} {y : Triple (old F h)} (v : e.Upgrade y)

theorem transition [Nontrivial R] (m : c.Common e) :
    z.triple.transition v.triple (Iso.refl F) =
      x.transition y (Iso.refl (old F h)) * (m.q ^ 2 * m.p) :=
  Jets.transition (Iso.refl (old F h)) (Iso.refl F) m.p m.q
    (m.adapted z.two v.two) (m.adapted z.three v.three) (m.adapted z.four v.four)

end Upgrade

end Chart

end Fresh

end WP.AlgebraicGeometry.MarkedCurves.Deligne
