import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetLogMetric
/-! The curvature read in an arbitrary analytic parameter space. -/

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

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]

def readMetric (i : Index Z) (f : V → Model e) (p u v : V) : ℝ :=
  hessian (Hermitian.J e) (logMetric m i) (fderiv ℝ f p u) (fderiv ℝ f p v) (f p)

theorem read_change {i j : Index Z} {p : V} {f g : V → Model e}
    (hf : AnalyticAt ℂ f p) (a : Arrow B) (hi : a.i = i) (hj : a.j = j)
    (ha : f p ∈ a.branch.change.source) (h : a.branch.change ∘ f =ᶠ[𝓝 p] g)
    (u v : V) : readMetric m i f p u v = readMetric m j g p u v := by
  subst i j
  unfold readMetric
  rw [log_invariant m a ha,← h.fderiv_eq,← h.eq_of_nhds,
    fderiv_comp p ((a.branch.analytic _ ha).differentiableAt.restrictScalars ℝ)
      (hf.differentiableAt.restrictScalars ℝ)]
  rfl

theorem read_comp {i : Index Z} {p : V} {f : V → Model e} {g : V → V}
    (hf : AnalyticAt ℂ f (g p)) (hg : AnalyticAt ℂ g p) (u v : V) :
    readMetric m i (f ∘ g) p u v =
      readMetric m i f (g p) (fderiv ℝ g p u) (fderiv ℝ g p v) := by
  unfold readMetric
  rw [fderiv_comp p (hf.differentiableAt.restrictScalars ℝ)
    (hg.differentiableAt.restrictScalars ℝ)]
  rfl

theorem read_as_hessian {i : Index Z} {p : Model d × ℂ} {f : Model d × ℂ → Model e}
    (hf : AnalyticAt ℂ f p) (hi : f p ∈ (Q i).coordinates.domain)
    {g : Model d × ℂ → ℝ} (hg : ContDiffAt ℝ ∞ g p)
    (h : g =ᶠ[𝓝 p] logMetric m i ∘ f) (u v : Model d × ℂ) :
    hessian (prodJ (Hermitian.J d)) g u v p = readMetric m i f p u v := by
  apply local_pull h hg
  · filter_upwards [(Q i).coordinates.isOpen.eventually_mem hi] with t ht
    exact log_smooth m ht
  · exact hf.eventually_analyticAt.mono fun _ hy => hy.contDiffAt.restrict_scalars ℝ
  · filter_upwards [hf.eventually_analyticAt] with y hy w
    rw [hy.differentiableAt.fderiv_restrictScalars ℝ]
    exact map_smul (fderiv ℂ f y) Complex.I w
end Fibre

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
