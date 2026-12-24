import Papers.WP.Proof.Local.RadialClockExchange
import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeRepointIsometry
import Batteries.Tactic.OpenPrivate

/-! The limiting radial measure under a uniform root agrees sample by sample in the
exchange coupling with the translated label occupation measure of the second tree. -/

noncomputable section
set_option autoImplicit false
open Set Filter MeasureTheory
open scoped unitInterval Topology
namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Mark.Repoint
open SignedPlaneTree OddBridge LimitComparison Boltzmann

open private ae_nonzero from
  Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeRepointIsometry

/-- The two continuous radial readouts have identical pushforward measures. -/
theorem clock_exchange_limit {m : ℕ → ℕ} {x y : ∀ n, Input (m n)} {p q : Observation}
    (hm : Tendsto m atTop atTop)
    (hp : Tendsto (fun n => observe (m n) (x n)) atTop (𝓝 p))
    (hq : Tendsto (fun n => observe (m n) (y n)) atTop (𝓝 q))
    (h₁ : p.2 ≠ 0) (h₂ : q.2 ≠ 0)
    (he : ∀ n, Exchanges (Nat.succ_pos (m n)) (x n) (y n)) :
    (volume : Measure I).map (fun t => p.1.2 (t, p.2)) =
      (volume : Measure I).map (fun t => q.1.1.2 t + pathNegativeMinimum q.1.1.2) := by
  exact map_clock_limit (fun n => measurable_clockRadius (m n) (x n) (x n).2.1)
    (fun n => measurable_clockRadius (m n) (y n) none) (by fun_prop) (by fun_prop)
    (fun n => clockRadius_exchange (m n) (he n)) fun t ht =>
      ⟨(clockRadius_limits hm hp h₁ ht).1, (clockRadius_limits hm hq h₂ ht).2⟩

abbrev RadialTriple := (C(I, ℝ) × C(I, ℝ)) × C(I × I, ℝ)

/-- Uniformly marked and minimum-pointed radial measures in one coupling. -/
theorem exists_radial_coupling {φ : ℕ → ℕ} {μ : ProbabilityMeasure RadialTriple}
    (hφ : Tendsto φ atTop atTop)
    (hμ : Tendsto (fun n => planeTripleLaw (φ n)) atTop (𝓝 μ)) :
    ∃ ν : ProbabilityMeasure (Observation × Observation), ν.map Prod.fst = μ.prod unitTimeLaw ∧
      ν.map Prod.snd = μ.prod unitTimeLaw ∧ ∀ᵐ w ∂ν.toMeasure,
        (volume : Measure I).map (fun t => w.1.1.2 (t, w.1.2)) =
          (volume : Measure I).map (fun t => w.2.1.1.2 t + pathNegativeMinimum w.2.1.1.2) := by
  obtain ⟨ψ, ν, hψ, hν, ha, hb⟩ := exists_coupling hφ hμ
  have hf : MeasurePreserving Prod.fst ν.toMeasure (μ.prod unitTimeLaw).toMeasure :=
    ⟨measurable_fst, congrArg ProbabilityMeasure.toMeasure ha⟩
  have hs : MeasurePreserving Prod.snd ν.toMeasure (μ.prod unitTimeLaw).toMeasure :=
    ⟨measurable_snd, congrArg ProbabilityMeasure.toMeasure hb⟩
  refine ⟨ν, ha, hb, ?_⟩
  filter_upwards [ae_pairs hψ hν, hf.quasiMeasurePreserving.ae (ae_nonzero μ),
    hs.quasiMeasurePreserving.ae (ae_nonzero μ)] with w hw h₁ h₂
  obtain ⟨m, x, hm, hx⟩ := hw
  exact clock_exchange_limit (x := x)
    (y := fun n => exchangeEquiv (Nat.succ_pos (m n)) (x n))
    hm hx.fst_nhds hx.snd_nhds h₁ h₂ (fun n => exchanges_exchange _ _)

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Mark.Repoint
