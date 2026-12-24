import Papers.WP.Proof.AlgebraicGeometry.ActualComplexMarkedOrbitTrace
import Mathlib.RingTheory.Complex
import Mathlib.RingTheory.Norm.Transitivity
import Papers.WP.Proof.Analysis.Cohomology.ActualOpenAtlasCutoffOverlap

/-! Every genuine local overlap has nonnegative signed real Jacobian in the chosen real basis. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale

local notation "ground" => Spec (CommRingCat.of ℂ)
variable {g n d : ℕ} {ι : Type}
variable {Y : ι → Family g n}

namespace Pieces

variable {P : Pieces Y d}

theorem determinant_complex {f : Model d → Model d} {x : RealModel d}
    (h : AnalyticAt ℂ f (complexify d x)) :
    0 ≤ (fderiv ℝ ((complexify d).symm ∘ f ∘ complexify d) x).det := by
  let e := complexify d
  let L := fderiv ℂ f (e x)
  have H : HasFDerivAt f (L.restrictScalars ℝ) (e x) :=
    h.differentiableAt.hasFDerivAt.restrictScalars ℝ
  have H' := (e.symm.hasFDerivAt).comp x (H.comp x e.hasFDerivAt)
  rw [H'.fderiv]
  change 0 ≤ LinearMap.det (e.symm.toLinearEquiv.toLinearMap ∘ₗ
    (L.toLinearMap.restrictScalars ℝ) ∘ₗ e.symm.toLinearEquiv.symm.toLinearMap)
  rw [LinearMap.det_conj (L.toLinearMap.restrictScalars ℝ) e.symm.toLinearEquiv,
    LinearMap.det_restrictScalars, Algebra.norm_complex_eq]
  exact Complex.normSq_nonneg _

namespace Arrow

variable {R : P.Pairs} (a : Arrow R)

def homeo : OpenPartialHomeomorph (RealModel d) (RealModel d) :=
  let e := (complexify d).toHomeomorph
  (e.toOpenPartialHomeomorph.trans a.branch.change).trans e.symm.toOpenPartialHomeomorph

theorem homeo_source : a.homeo.source = (realDiagram R).overlap a := by
  ext x
  change ((x ∈ (Set.univ : Set (RealModel d)) ∧
    complexify d x ∈ a.branch.change.source) ∧
    a.branch.change (complexify d x) ∈ (Set.univ : Set (Model d))) ↔
    complexify d x ∈ a.branch.change.source
  simp

theorem homeo_eq : ⇑a.homeo = (realDiagram R).arrow a := rfl

theorem det_nonneg {x : RealModel d} (hx : x ∈ a.homeo.source) :
    0 ≤ (fderiv ℝ a.homeo x).det := by
  rw [a.homeo_source] at hx
  exact determinant_complex (a.branch.analytic _ hx)

theorem derivative {x : RealModel d} (hx : x ∈ a.homeo.source) :
    HasFDerivAt a.homeo (fderiv ℝ a.homeo x) x := by
  rw [a.homeo_source] at hx
  exact (((realDiagram R).smooth a).contDiffAt
    (((realDiagram R).overlapOpen a).mem_nhds hx)).differentiableAt (by simp) |>.hasFDerivAt

end Arrow

end Pieces

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale
