import Papers.WP.Proof.AlgebraicGeometry.ActualComplexFibreProjection
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexFibreCharts

/-! In a local product chart the geometric comparison determines the horizontal
differential on every branch meeting the support of the source cutoff. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MeasureTheory Filter WP.Geometry.Cohomology
open scoped ENNReal NNReal Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Collision
open WP.External.TopPairing Pieces

namespace FibrePatch

variable {g n r k d e M N : ℕ} {ι κ : Type} {Y : ι → Family g n} {Z : κ → Family r k}
    {P : Pieces Y d} {Q : Pieces Z e} {R : P.Pairs} {S : Q.Pairs}
    {F : OpenSmoothChartMap (realDiagram S) (realDiagram R)}
    {U : FiniteCover P N} {V : FiniteCover Q M}
    {D : Subdivision e M N} {h : e = d + 1}

structure Adapted (F : OpenSmoothChartMap (realDiagram S) (realDiagram R))
    (U : FiniteCover P N) (V : FiniteCover Q M) (D : Subdivision e M N)
    (h : e = d + 1) : Prop where
  covers : ∀ i, Function.support (V.normalized S i).realWeight ⊆ D.region i
  local_chart : ∀ i j k x, x ∈ (D.patch i j k).dom →
    (V.normalized S i).realWeight ((D.patch i j k).fn x) ≠ 0 →
    (D.patch i j k).dom ∈ 𝓝 x ∧
    ∃ a : Arrow R,
      (realDiagram R).source a = F.onIndex (V.normalized S i).target ∧
      (realDiagram R).target a = (U.normalized R j).target ∧
      F.onChart (V.normalized S i).target ((D.patch i j k).fn x) ∈ (realDiagram R).overlap a ∧
      (fun y => (realDiagram R).arrow a
        (F.onChart (V.normalized S i).target ((D.patch i j k).fn y))) =ᶠ[𝓝 x] projection h

namespace Adapted

variable (J : Adapted F U V D h)

include J in
theorem slope (i : Fin M) (j : Fin N) (z : Column d) :
    ∃ L : RealModel e →L[ℝ] RealModel d,
      (D.slices h).jac i j z ≠ 0 →
      (V.normalized S i).realWeight ((D.slices h).lift i j z) ≠ 0 →
      L.comp ((D.patch i j z.2.1).deriv (coordinates h (z.1,z.2.2))) = projection h ∧
      ∃ a : Arrow R,
        (realDiagram R).source a = F.onIndex (V.normalized S i).target ∧
        (realDiagram R).target a = (U.normalized R j).target ∧
        F.onChart (V.normalized S i).target ((D.slices h).lift i j z) ∈
          (realDiagram R).overlap a ∧
        (realDiagram R).arrow a (F.onChart (V.normalized S i).target
          ((D.slices h).lift i j z)) = z.1 ∧
        L = (fderiv ℝ ((realDiagram R).arrow a)
          (F.onChart (V.normalized S i).target ((D.slices h).lift i j z))).comp
          (fderiv ℝ (F.onChart (V.normalized S i).target) ((D.slices h).lift i j z)) := by
  by_cases hj : (D.slices h).jac i j z = 0
  · exact ⟨0, fun hn => (hn hj).elim⟩
  by_cases hw : (V.normalized S i).realWeight ((D.slices h).lift i j z) = 0
  · exact ⟨0, fun _ hn => (hn hw).elim⟩
  obtain ⟨hx, a, hs, ht, ho, he⟩ := J.local_chart i j z.2.1 _ (D.in_domain h i j z hj) hw
  have hi := (V.normalized S i).inside ((V.normalized S i).supportReal hw)
  have hf := ((F.smooth (V.normalized S i).target).contDiffAt
    (((realDiagram S).chartOpen _).mem_nhds hi)).differentiableAt (by simp)
  have hg := (((realDiagram R).smooth a).contDiffAt
    (((realDiagram R).overlapOpen _).mem_nhds ho)).differentiableAt (by simp)
  exact ⟨_, fun _ _ => ⟨projection_derivative h (D.patch i j z.2.1) hx _ _ hf hg he,
    a, hs, ht, ho, he.self_of_nhds.trans (projection_coordinates h _), rfl⟩⟩

def charts : FibreCharts F U V parameterMeasure where
  slices := D.slices h
  covers := J.covers
  tangent i j z := (J.slope i j z).choose
  compares i j z hj hw := ((J.slope i j z).choose_spec hj hw).2

theorem differential (i : Fin M) (j : Fin N) (z : Column d)
    (hj : (D.slices h).jac i j z ≠ 0)
    (hw : (V.normalized S i).realWeight ((D.slices h).lift i j z) ≠ 0) :
    (J.charts.tangent i j z).comp ((D.patch i j z.2.1).deriv (coordinates h (z.1,z.2.2))) =
      projection h :=
  ((J.slope i j z).choose_spec hj hw).1

end Adapted

end FibrePatch

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Collision
