import Mathlib.MeasureTheory.Group.FundamentalDomain
import Mathlib.Topology.MetricSpace.Cauchy
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.LpSpace.Complete

/-! Propagate almost-everywhere convergence of a sequence whose pointwise
mutual distances are deck invariant, using an actual fundamental domain. -/

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace WP.V5.Spectral.OriginalWeakForm

variable {G X E : Type*} [Group G] [Countable G] [MulAction G X]
  [MeasurableSpace X] [MeasurableConstSMul G X] {μ : Measure X}
  [SMulInvariantMeasure G X μ] [PseudoMetricSpace E]

/-- Deck invariance of mutual distances suffices to propagate the pointwise
Cauchy property from a fundamental domain. No coordinate-value invariance is used. -/
theorem ae_cauchySeq_of_fundamentalDomain {D : Set X} (hD : IsFundamentalDomain G D μ)
    (hs : MeasurableSet D) (v : ℕ → X → E)
    (hInv : ∀ (g : G) (x : X) (m n : ℕ),
      dist (v m (g • x)) (v n (g • x)) = dist (v m x) (v n x))
    (hv : ∀ᵐ x ∂μ.restrict D, CauchySeq (fun n => v n x)) :
    ∀ᵐ x ∂μ, CauchySeq (fun n => v n x) := by
  have hOn : ∀ᵐ x ∂μ, x ∈ D → CauchySeq (fun n => v n x) := (ae_restrict_iff' hs).mp hv
  have hAll : ∀ᵐ x ∂μ, ∀ g : G, g • x ∈ D → CauchySeq (fun n => v n (g • x)) :=
    ae_all_iff.mpr fun g => (measurePreserving_smul (μ := μ) g).quasiMeasurePreserving.ae hOn
  filter_upwards [hAll, hD.ae_covers] with x hx ⟨g, hg⟩
  apply Metric.cauchySeq_iff.mpr
  intro ε hε
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp (hx g hg) ε hε
  exact ⟨N, fun m hm n hn => hInv g x m n ▸ hN m hm n hn⟩

section L2

variable {W : Type*} [NormedAddCommGroup W] [CompleteSpace W]

/-- A sequence converging in the `L²` metric along its original representatives
has a single subsequence converging almost everywhere on the same measure. -/
theorem exists_strictMono_ae_tendsto_of_cauchyLp (v : ℕ → X → W)
    (hv : ∀ n, MemLp (v n) 2 μ)
    (hc : CauchySeq (fun n => (hv n).toLp (v n))) :
    ∃ f : Lp W 2 μ, ∃ k : ℕ → ℕ, StrictMono k ∧
      (∀ᵐ x ∂μ, Tendsto (fun n => v (k n) x) atTop (𝓝 (f x))) := by
  obtain ⟨f, hf⟩ := cauchySeq_tendsto_of_complete hc
  have hMeasure := tendstoInMeasure_of_tendsto_Lp hf
  obtain ⟨k, hk, hpoint⟩ := hMeasure.exists_seq_tendsto_ae
  have hRep : ∀ᵐ x ∂μ, ∀ n : ℕ, (hv n).toLp (v n) x = v n x :=
    ae_all_iff.mpr fun n => (hv n).coeFn_toLp
  refine ⟨f, k, hk, ?_⟩
  filter_upwards [hpoint, hRep] with x hx hx'
  exact (show (fun n => v (k n) x) = _ from funext fun n => (hx' (k n)).symm) ▸ hx

/-- A pointwise almost-everywhere limit of an `L²`-Cauchy sequence is
represented by its `L²` limit, over any measure. -/
theorem memLp_and_tendsto_toLp_of_cauchy_ae (f : X → W) (v : ℕ → X → W)
    (hv : ∀ n, MemLp (v n) 2 μ)
    (hc : CauchySeq (fun n => (hv n).toLp (v n)))
    (hf : ∀ᵐ x ∂μ, Tendsto (fun n => v n x) atTop (𝓝 (f x))) :
    ∃ hfLp : MemLp f 2 μ, Tendsto (fun n => (hv n).toLp (v n)) atTop (𝓝 (hfLp.toLp f)) := by
  obtain ⟨g, hg⟩ := cauchySeq_tendsto_of_complete hc
  obtain ⟨k, hk, hAE⟩ := (tendstoInMeasure_of_tendsto_Lp hg).exists_seq_tendsto_ae
  have hRep : ∀ᵐ x ∂μ, ∀ n : ℕ, (hv n).toLp (v n) x = v n x :=
    ae_all_iff.mpr fun n => (hv n).coeFn_toLp
  have hfg : f =ᵐ[μ] g := by
    filter_upwards [hf, hAE, hRep] with x hx hy hEq
    have h := hx.comp hk.tendsto_atTop
    have hFun : (fun n => (hv (k n)).toLp (v (k n)) x) = (fun n => v (k n) x) :=
      funext fun n => hEq (k n)
    rw [hFun] at hy
    exact tendsto_nhds_unique h hy
  have hL : MemLp f 2 μ := (Lp.memLp g).ae_eq hfg.symm
  have hEq : hL.toLp f = g := Lp.ext (hL.coeFn_toLp.trans hfg)
  exact ⟨hL, hEq ▸ hg⟩

end L2
end WP.V5.Spectral.OriginalWeakForm
