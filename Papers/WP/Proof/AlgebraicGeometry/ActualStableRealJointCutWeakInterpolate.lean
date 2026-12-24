import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutWeakReference

/-! Interpolating polynomial families of signed densities at finitely many fixed parameters. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Filter MeasureTheory Metric Set ContinuousAlternatingMap
open scoped Topology ContDiff Convolution
open WP.Geometry.Cohomology WP.External
namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical.Weak

open ComplexEtale Surface.Degree
variable {d k l : ℕ}
local notation "E" => RealModel d
local notation "W" => actualRealContinuousWedge


def node (i : Fin (d + 1)) : ℝ := i.val
def slot (i : Fin (d + 1)) (t : ℝ) := (Lagrange.basis Finset.univ node i).eval t

theorem interpolate {f : ℝ → ℝ} (h : ∃ p : Polynomial ℝ, p.natDegree ≤ d ∧
    ∀ t, f t = p.eval t) (t : ℝ) :
    f t = ∑ i : Fin (d + 1), slot i t * f (node i) := by
  obtain ⟨p, hp, he⟩ := h
  have hv : Set.InjOn (node (d := d)) (↑(Finset.univ : Finset (Fin (d + 1)))) := by
    intro i _ j _ h
    exact Fin.ext (Nat.cast_injective (R := ℝ) h)
  have hh : p.degree < ((Finset.univ : Finset (Fin (d + 1))).card : WithBot ℕ) := by
    refine Polynomial.degree_le_natDegree.trans_lt ?_
    rw [Finset.card_univ, Fintype.card_fin]
    exact WithBot.coe_lt_coe.mpr (Nat.lt_succ_of_le hp)
  conv_lhs => rw [he, Lagrange.eq_interpolate hv hh, Lagrange.interpolate_apply,
    Polynomial.eval_finsetSum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Polynomial.eval_mul, Polynomial.eval_C, mul_comm, he]
  rfl

variable {N : ℕ} {μ : Fin N → RealModel d → ℝ} {r : ℝ}

theorem NullDerivative.vanish {F : Fin N → E → ℝ} (h : NullDerivative r μ F)
    (hm : ∀ k, Measurable (μ k)) (hr : 0 < r) {p : ℝ → ℝ}
    (hp : Continuous p) (hz : p 0 = 0) :
    (∀ᶠ s in 𝓝[>] 0, ∀ k, Integrable
      (fun y => deriv (rise s) (μ k y) * p (μ k y) * F k y)) ∧
    Tendsto (fun s => ∑ k, ∫ y, deriv (rise s) (μ k y) * p (μ k y) * F k y)
      (𝓝[>] 0) (𝓝 0) := by
  let t := r / 8
  have ht : ∀ᶠ s in 𝓝[>] 0, 0 < s ∧ s ≤ t := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (gt_mem_nhds (show 0 < t by unfold t; positivity))] with s hs hh using
        ⟨hs, le_of_lt hh⟩
  have hc : 4 * t < r := by unfold t; linarith
  refine ⟨ht.mono fun s hs => (h.average hm hp hs.1 hs.2 hc).1, ?_⟩
  have hl := (average_small hp hz).mul_const (∑ k, ∫ y, deriv (rise t) (μ k y) * F k y)
  rw [zero_mul] at hl
  exact hl.congr' (ht.mono fun s hs => (h.average hm hp hs.1 hs.2 hc).2.symm)

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical.Weak
