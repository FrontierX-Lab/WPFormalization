import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneActualLocalTriple
import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneFreshLogarithmicComparison

/-! The forgetful determinant identity over local bases on the no-contraction locus. -/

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

/-- All three powers use a common Cartier parameter and the actual residue trivialization. -/
structure Frame where
  chart : Chart F h
  previous : Triple (old F h)
  extended : chart.Upgrade previous

theorem frame_exists [IsLocalRing R] [IsNoetherianRing R] [Algebra ℂ R]
    (hr : 2 < 2 * g + n) : Nonempty (Frame F h) := by
  let : Algebra ℚ R := ((algebraMap ℂ R).comp (algebraMap ℚ ℂ)).toAlgebra
  obtain ⟨c⟩ := chart_exists F h
  obtain ⟨x⟩ := local_triple (old F h) hr
  obtain ⟨z⟩ := c.upgrade x hr
  exact ⟨⟨c,x,z⟩⟩

namespace Frame

variable {F h} (x y z : Frame F h)

def current : Triple F := x.extended.triple

def coefficient : Rˣ := x.chart.scale ^ 2

def psi : Rˣ := x.chart.psiChange y.chart

theorem cotangent (w : Γ(markedCotangent F (Fin.last n), ⊤)) :
    y.chart.psiRead w = (x.psi y : R) * x.chart.psiRead w :=
  x.chart.psiChange_apply y.chart w

theorem determinant [Nontrivial R] :
    x.current.transition y.current (Iso.refl F) * x.coefficient * y.coefficient⁻¹ =
      x.previous.transition y.previous (Iso.refl (old F h)) * x.psi y :=
  x.extended.logarithmic_comparison y.extended

theorem cocycle : x.psi z = y.psi z * x.psi y := by
  apply Units.ext
  have h₁ := x.cotangent z (x.chart.psiRead.symm 1)
  have h₂ := y.cotangent z (x.chart.psiRead.symm 1)
  rw [x.cotangent y, Equiv.apply_symm_apply, mul_one] at h₂
  rw [Equiv.apply_symm_apply, mul_one] at h₁
  exact h₁.symm.trans h₂

end Frame

end Fresh

end WP.AlgebraicGeometry.MarkedCurves.Deligne
