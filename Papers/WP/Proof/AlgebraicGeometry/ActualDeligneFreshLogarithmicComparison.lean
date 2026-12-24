import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneMarkedCotangentTransition
import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneResidueNormalizedTransition

/-! The actual local determinant identity for forgetting a mark without contraction. -/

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

def psiChange (e : Chart F h) : Rˣ :=
  ((show IsUnit (e.psiRead (c.psiRead.symm 1)) by
    obtain ⟨m⟩ := c.common e
    rw [m.psi_transition, Equiv.apply_symm_apply, mul_one]
    exact m.p.isUnit)).unit

theorem psiChange_apply (e : Chart F h) (z : Γ(Ψ,⊤)) :
    e.psiRead z = (c.psiChange e : R) * c.psiRead z := by
  obtain ⟨m⟩ := c.common e
  change e.psiRead z = e.psiRead (c.psiRead.symm 1) * c.psiRead z
  rw [m.psi_transition, m.psi_transition, Equiv.apply_symm_apply, mul_one]

namespace Upgrade

variable {c e : Chart F h} {x y : Triple (old F h)} (z : c.Upgrade x) (v : e.Upgrade y)

def residueTransition : Rˣ :=
  z.triple.transition v.triple (Iso.refl F) * c.scale ^ 2 * (e.scale ^ 2)⁻¹

theorem logarithmic_comparison [Nontrivial R] :
    z.residueTransition v = x.transition y (Iso.refl (old F h)) * c.psiChange e := by
  obtain ⟨m⟩ := c.common e
  have he : c.psiChange e = m.p := by
    apply Units.ext
    change e.psiRead (c.psiRead.symm 1) = (m.p : R)
    rw [m.psi_transition, Equiv.apply_symm_apply, mul_one]
  rw [he]
  exact z.normalized v m

end Upgrade

end Chart

end Fresh

end WP.AlgebraicGeometry.MarkedCurves.Deligne
