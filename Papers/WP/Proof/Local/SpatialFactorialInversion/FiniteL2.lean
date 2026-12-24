import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
open Set MeasureTheory Filter
open scoped BigOperators Topology
universe u v
namespace WP.V5.Local.SpatialInversion

/-- Finite L2 inversion allows the actual sample-space type to vary with
the genus. No common moduli carrier or unproved covariance field is used. -/
theorem finite_weighted_l2_tendsto_zero
    {ι : Type u} (I : Finset ι) (w : ι → ℝ)
    {Ω : ℕ → Type v} [∀ k, MeasurableSpace (Ω k)] (μ : (k : ℕ) → Measure (Ω k))
    (V : (i : ι) → (k : ℕ) → Ω k → ℝ)
    (hV : ∀ i ∈ I, ∀ k, MemLp (V i k) 2 (μ k))
    (ht : ∀ i ∈ I, Tendsto (fun k => ∫ x, (V i k x)^2 ∂μ k) atTop (𝓝 0)) :
    Tendsto (fun k => ∫ x, (∑ i ∈ I,w i*V i k x)^2 ∂μ k) atTop (𝓝 0) := by
  classical
  have hb (k : ℕ) :
      (∫ x, (∑ i ∈ I,w i*V i k x)^2 ∂μ k)≤
        (∑ i ∈ I,(w i)^2)*∑ i ∈ I,(∫ x, (V i k x)^2 ∂μ k) := by
    have hl : Integrable (fun x => (∑ i ∈ I,w i*V i k x)^2) (μ k) :=
      (memLp_finsetSum I fun i hi => (hV i hi k).const_mul (w i)).integrable_sq
    have hr : Integrable (fun x => (∑ i ∈ I,(w i)^2)*∑ i ∈ I,(V i k x)^2) (μ k) :=
      (integrable_finsetSum I fun i hi => (hV i hi k).integrable_sq).const_mul _
    calc
      _ ≤ ∫ x, (∑ i ∈ I,(w i)^2)*∑ i ∈ I,(V i k x)^2 ∂μ k :=
        integral_mono hl hr (fun x => Finset.sum_mul_sq_le_sq_mul_sq I w (fun i => V i k x))
      _ = _ := by
        rw [integral_const_mul,integral_finsetSum I (fun i hi => (hV i hi k).integrable_sq)]
  have hs : Tendsto (fun k => (∑ i ∈ I,(w i)^2)*∑ i ∈ I,(∫ x, (V i k x)^2 ∂μ k))
      atTop (𝓝 0) := by
    simpa only [Finset.sum_const_zero,mul_zero] using
      (tendsto_finsetSum I ht).const_mul (∑ i ∈ I,(w i)^2)
  exact squeeze_zero (fun _ => integral_nonneg fun _ => sq_nonneg _) hb hs

end WP.V5.Local.SpatialInversion
