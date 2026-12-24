import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetPatchBranch
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexFibreRelativeLocalPull
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexFibreRelativeGauge
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexMarkedChernConnection
/-! Local curvature of the metric on a marked cotangent line. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget

open WP.Geometry.Prestable WP.Geometry.Cohomology Pieces StableMarkedFamilyOver
open Clutch.Contract Filter
open scoped _root_.Topology ContDiff
local notation "k" => Spec (CommRingCat.of ℂ)

variable {g n d e : ℕ} {ι κ : Type} {Y : ι → Family g n} {Z : κ → Family g (n + 1)}

namespace Fibre

open Tail SepTree.Cutting

open Metric

variable {hr : 2 < 2 * g + n} {P : Pieces Y d} {Q : Pieces Z e}
    {F : Projection (stableSystem hr) Q P} {C : StableMarkedCurveFamily k g n}


open Moving Moving.FibreIntegral Moving.FibreIntegral.Relative

variable [∀ i, LocallyOfFiniteType (Z i).ground]
    {l : Fin (n + 1)} {B : Q.Pairs} (m : Hermitian.Metric (line B l))

def logMetric (i : Index Z) (t : Model e) := Real.log (m.normSq i t)

theorem log_smooth {i : Index Z} {t : Model e} (h : t ∈ (Q i).coordinates.domain) :
    ContDiffAt ℝ ∞ (logMetric m i) t :=
  ((m.smooth i).contDiffAt ((Q i).coordinates.isOpen.mem_nhds h)).log
    (m.positive i t h).ne'

theorem log_invariant (a : Arrow B) {t : Model e} (h : t ∈ a.branch.change.source)
    (u v : Model e) :
    hessian (Hermitian.J e) (logMetric m a.i) u v t =
      hessian (Hermitian.J e) (logMetric m a.j) (fderiv ℝ a.branch.change t u)
        (fderiv ℝ a.branch.change t v) (a.branch.change t) := by
  let A := a.branch.change
  have ht := a.branch.target (A.map_source h)
  have ha := a.branch.analytic t h
  have hf : ContDiffAt ℝ ∞ (logMetric m a.j ∘ A) t :=
    (log_smooth m ht).comp t (ha.contDiffAt.restrict_scalars ℝ)
  refine (Relative.gauge hf (change_holomorphic B l a t h)
    ((line B l).nonzero a t h) ?_ u v).trans ?_
  · filter_upwards [A.open_source.eventually_mem h] with y hy
    have hn := (line B l).nonzero a y hy
    have hp := m.positive a.j (A y) (a.branch.target (A.map_source hy))
    have hm : m.normSq a.i y =
        Complex.normSq ((line B l).changeFrame a y) * m.normSq a.j (A y) := m.compatible a y hy
    change Real.log (m.normSq _ _) = _ + _
    rw [hm,Real.log_mul (Complex.normSq_pos.mpr hn).ne' hp.ne',add_comm]
    rfl
  apply local_pull (F := A) (Eventually.of_forall fun _ => rfl) hf
  · filter_upwards [(Q a.j).coordinates.isOpen.eventually_mem ht] with y hy
    exact log_smooth m hy
  · exact ha.eventually_analyticAt.mono fun _ hy => hy.contDiffAt.restrict_scalars ℝ
  · filter_upwards [ha.eventually_analyticAt] with y hy v
    rw [hy.differentiableAt.fderiv_restrictScalars ℝ]
    exact map_smul (fderiv ℂ A y) Complex.I v
end Fibre

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
