import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicWaistPower

/-! A single integral winding for every starting point in a logarithmic waist disc. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Metric Set Filter
open scoped Topology ContDiff ComplexConjugate Real

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Surface.Realizable

variable {z w : ℂ} {r : ℝ} {f g : ℂ → ℂ}

variable {L : ℝ}
local notation "τ" => (2 * (π : ℂ) * Complex.I)

theorem waist_segment (_hr : 0 < r) (hL : 0 < L) (hs : L < r)
    (hy : z ∈ ball (0 : ℂ) r) {t : ℝ} (ht : t ∈ uIcc 0 L) :
    z + (t : ℂ) ∈ ball (0 : ℂ) (2 * r) := by
  rw [uIcc_of_le hL.le] at ht
  rw [mem_ball_zero_iff] at hy ⊢
  have he := norm_add_le z (t : ℂ)
  rw [Complex.norm_real,Real.norm_of_nonneg ht.1] at he
  linarith [ht.2]

theorem waist_log_increment (hr : 0 < r) (hL : 0 < L) (hs : L < r)
    (hf : AnalyticOnNhd ℂ f (ball 0 (2 * r)))
    (hn : ∀ z ∈ ball (0 : ℂ) (2 * r), f z ≠ 0)
    (hp : ∀ z ∈ ball (0 : ℂ) r, f (z + L) = f z) :
    ∃ (g : ℂ → ℂ) (k : ℤ), DifferentiableOn ℂ g (ball 0 (2 * r)) ∧
      (∀ z ∈ ball (0 : ℂ) (2 * r),
        Complex.exp (g z) = f z ∧ deriv g z = deriv f z / f z) ∧
      ∀ z ∈ ball (0 : ℂ) r, g (z + L) - g z = k * τ := by
  obtain ⟨G,hG,he⟩ := waist_log_branch (by positivity) hf.differentiableOn hn
  have ht (z : ℂ) (hz : z ∈ ball (0 : ℂ) r) :=
    waist_segment hr hL hs hz (right_mem_uIcc (a := 0) (b := L))
  have hb : ball (0 : ℂ) r ⊆ ball 0 (2 * r) := ball_subset_ball (by linarith)
  have hl (z : ℂ) (hz : z ∈ ball (0 : ℂ) r) :
      Complex.exp (G (z + L)) = Complex.exp (G z) := by
    rw [(he _ (ht _ hz)).1,(he _ (hb hz)).1,hp z hz]
  have ho := mem_ball_self (x := (0 : ℂ)) hr
  obtain ⟨k,hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp (hl 0 ho)
  refine ⟨G,k,hG,fun z hz => ⟨(he z hz).1,(he z hz).2.1⟩,fun z hz => ?_⟩
  have hc : ContinuousOn (fun z => G (z + L)) (ball (0 : ℂ) r) :=
    hG.continuousOn.comp (continuous_id.add continuous_const).continuousOn ht
  rw [Sphere.constant_increment (convex_ball (0 : ℂ) r).isPreconnected hc
    (hG.continuousOn.mono hb) hl hz ho,hk,add_sub_cancel_left]

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Surface.Realizable
