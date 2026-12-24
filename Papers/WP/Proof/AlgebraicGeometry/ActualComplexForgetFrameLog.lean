import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetReadMetric
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexFibreRelativeLogCut
/-! Regular and singular germs of logarithmic cotangent norms. -/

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

def InFrame (i : Index Z) (f : Model e → ℝ) (y : Model e) : Prop :=
  y ∈ (Q i).coordinates.domain ∧
    ∃ c : Model e → ℂ, AnalyticAt ℂ c y ∧ c y ≠ 0 ∧
      ∀ᶠ t in 𝓝 y, f t = logMetric m i t + Real.log (Complex.normSq (c t))

variable {m} {i : Index Z} {f : Model e → ℝ} {y : Model e}

theorem InFrame.near (h : InFrame m i f y) : ∀ᶠ t in 𝓝 y, InFrame m i f t := by
  obtain ⟨hy,c,hc,hn,he⟩ := h
  filter_upwards [(Q i).coordinates.isOpen.eventually_mem hy,
    hc.eventually_analyticAt,hc.continuousAt.eventually_ne hn,he.eventually_nhds]
    with t ht ha hb hd
  exact ⟨ht,c,ha,hb,hd⟩

theorem InFrame.smooth (h : InFrame m i f y) : ContDiffAt ℝ ∞ f y := by
  obtain ⟨hy,c,hc,hn,he⟩ := h
  have hs : ContDiffAt ℝ ∞ c y := hc.contDiffAt.restrict_scalars ℝ
  have hq : ContDiffAt ℝ ∞ (fun t => Complex.normSq (c t)) y := by
    simp only [Complex.normSq_eq_norm_sq]
    exact hs.norm_sq ℂ
  exact ((log_smooth m hy).add (hq.log (Complex.normSq_pos.mpr hn).ne')).congr_of_eventuallyEq he

theorem InFrame.curvature (h : InFrame m i f y) (u v : Model e) :
    hessian (Hermitian.J e) f u v y = hessian (Hermitian.J e) (logMetric m i) u v y := by
  obtain ⟨hy,c,hc,hn,he⟩ := h
  exact Relative.gauge (log_smooth m hy) hc hn he u v

theorem InFrame.pull (h : InFrame m i f y) {p : Model d × ℂ} {F : Model d × ℂ → Model e}
    (ha : AnalyticAt ℂ F p) (hy : F p = y)
    {g : Model d × ℂ → ℝ} (hg : ContDiffAt ℝ ∞ g p) (he : g =ᶠ[𝓝 p] f ∘ F)
    (u v : Model d × ℂ) :
    hessian (prodJ (Hermitian.J d)) g u v p = readMetric m i F p u v := by
  subst y
  refine Eq.trans (local_pull he hg (h.near.mono fun _ ht => ht.smooth)
    (ha.eventually_analyticAt.mono fun _ ht => ht.contDiffAt.restrict_scalars ℝ)
    ?_ u v) (h.curvature _ _)
  filter_upwards [ha.eventually_analyticAt] with t ht w
  rw [ht.differentiableAt.fderiv_restrictScalars ℝ]
  exact map_smul (fderiv ℂ F t) Complex.I w
end Fibre

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
