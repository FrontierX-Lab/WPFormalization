import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutSamplePower

/-! Finite curvature probes determining the density, in any prescribed positive cube. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical

open ComplexEtale

variable {d : ℕ}
local notation "V" => RealModel d

namespace Surgery

open Set
variable (κ : Type) [Fintype κ]

theorem sample_density (d : ℕ) {b : ℝ} (hb : 0 < b) :
    ∃ (J : Type) (_ : Fintype J) (t : J → κ → ℝ) (r : J → (κ → ℝ) → ℝ),
      (∀ j i, t j i ∈ Icc 0 b) ∧ (∀ j, Continuous (r j)) ∧
      ∀ (Ω : Alt d 2) (H : κ → Alt d 2) (c : κ → ℝ), (∀ i, c i ∈ Icc 0 b) →
        liouville (Ω + ∑ i, c i • H i) =
          ∑ j, r j c * liouville (Ω + ∑ i, t j i • H i) := by
  obtain ⟨I, _, f, hf, h⟩ := expansion_power κ d d
  let k (c : κ → ℝ) (i : κ) := max 0 (min b (c i))
  have hk : Continuous k := continuous_pi fun i =>
    continuous_const.max (continuous_const.min (continuous_apply i))
  obtain ⟨J, _, t, r, hr, ht⟩ := samples (f ∘ k) (hf.comp hk)
  refine ⟨J, inferInstance, k ∘ t, r, fun j i =>
    ⟨le_max_left _ _, max_le hb.le (min_le_left _ _)⟩, hr, ?_⟩
  intro Ω H c hc
  obtain ⟨z, hz⟩ := h Ω H
  let B := Pi.basisFun ℝ (Fin (2 * d))
  have he (a : κ → ℝ) : liouville (Ω + ∑ i, a i • H i) =
      ∑ i, f a i * (z i B / (d.factorial : ℝ)) := by
    rw [liouville, hz, ContinuousAlternatingMap.sum_apply, Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ => by
      rw [ContinuousAlternatingMap.smul_apply, smul_eq_mul, mul_div_assoc]
  have he' : k c = c := funext fun i =>
    (congrArg (max 0) (min_eq_right (hc i).2)).trans (max_eq_right (hc i).1)
  simp_rw [he]
  simpa only [Function.comp_apply, he'] using ht (fun i => z i B / d.factorial) c

end Surgery

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical
