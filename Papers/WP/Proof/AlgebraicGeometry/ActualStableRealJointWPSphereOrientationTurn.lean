import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSphereOrientationDifferential

/-! Turns of small circles at regular points of either orientation. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Set Function Filter Metric MeasureTheory
open scoped Topology ComplexConjugate

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Surface.Sphere
namespace Monodromy

open WP.CircleLift WP.Analysis.PlanarRegularity WP.Analysis.PlanarRegularity.Beltrami

variable {f : ℂ → ℂ} {x y a : ℂ} {r : ℝ}

def turnAt (f : ℂ → ℂ) (x : ℂ) (n : ℤ) : Prop :=
  ∀ᶠ (r : ℝ) in 𝓝[>] (0 : ℝ),
    ∃ (hc : Continuous fun z : Circle => f (x + z * (r : ℂ)) - f x)
      (hn : ∀ z : Circle, f (x + z * (r : ℂ)) - f x ≠ 0), turn _ hc hn = n

theorem turn_part (h : ∀ᶠ z in 𝓝 x, ContinuousAt f z) {A : ℂ → ℂ} {n : ℤ}
    (hc : ∃ U ∈ 𝓝 x, ∀ w ∈ U, w ≠ x → ‖f w - f x - A (w - x)‖ < ‖A (w - x)‖)
    (ha : ∀ r : ℝ, 0 < r → ∃ (hd : Continuous fun z : Circle => A (z * (r : ℂ)))
        (hn : ∀ z : Circle, A (z * (r : ℂ)) ≠ 0), turn _ hd hn = n) : turnAt f x n := by
  obtain ⟨U, hu, he⟩ := hc
  obtain ⟨ε, hε, hU⟩ := Metric.mem_nhds_iff.mp (inter_mem hu h)
  filter_upwards [Ioo_mem_nhdsGT hε] with r hr
  let γ := fun z : Circle => x + z * (r : ℂ)
  have hγ : Continuous γ := continuous_const.add (continuous_subtype_val.mul continuous_const)
  have hs (z : Circle) : γ z ∈ U ∧ ContinuousAt f (γ z) := by
    apply hU
    simpa [γ, mem_ball, dist_eq_norm, Real.norm_of_nonneg hr.1.le] using hr.2
  have hm (z : Circle) : ‖f (γ z) - f x - A (z * (r : ℂ))‖ < ‖A (z * (r : ℂ))‖ := by
    have hn : γ z ≠ x := by
      exact fun hd => mul_ne_zero z.coe_ne_zero (Complex.ofReal_ne_zero.mpr hr.1.ne')
        (add_left_cancel (hd.trans (add_zero _).symm))
    simpa only [γ, add_sub_cancel_left] using he (γ z) (hs z).1 hn
  have hn (z : Circle) : f (γ z) - f x ≠ 0 := by
    intro hz
    have ht := hm z
    rw [hz, zero_sub, norm_neg] at ht
    exact ht.false
  have ht : Continuous (f ∘ γ) := continuous_iff_continuousAt.mpr
    (fun z => (hs z).2.comp hγ.continuousAt)
  obtain ⟨hd, hn', hh⟩ := ha r hr.1
  exact ⟨ht.sub continuous_const, hn,
    (turn_near (hf := hd) (hn := hn') hm).symm.trans hh⟩

theorem turn_direct (h : DifferentiableAt ℝ f x) (hc : ∀ᶠ z in 𝓝 x, ContinuousAt f z)
    (hp : 0 < (fderiv ℝ f x).det) : turnAt f x 1 := by
  have ht := dominates_main hp
  have ha := norm_pos_iff.mp ((norm_nonneg _).trans_lt ht)
  refine turn_part hc (A := fun z => z * mainPart f x)
    (near_part h (A := fun z => z * mainPart f x)
    (B := fun z => conj z * oppositePart f x) (differential_parts f x)
    (fun _ => norm_mul _ _) (fun _ => by rw [norm_mul, Complex.norm_conj]) ht) ?_
  intro r hr
  have hn (z : Circle) := mul_ne_zero z.coe_ne_zero (Complex.ofReal_ne_zero.mpr hr.ne')
  exact ⟨_, _, (turn_scale _ hn ha).trans (turn_radius hr)⟩

theorem turn_reverse (h : DifferentiableAt ℝ f x) (hc : ∀ᶠ z in 𝓝 x, ContinuousAt f z)
    (hp : (fderiv ℝ f x).det < 0) : turnAt f x (-1) := by
  have ht := dominates_opposite hp
  have ha := norm_pos_iff.mp ((norm_nonneg _).trans_lt ht)
  refine turn_part hc (A := fun z => conj z * oppositePart f x)
    (near_part h (A := fun z => conj z * oppositePart f x)
    (B := fun z => z * mainPart f x) (fun z => (differential_parts f x z).trans (add_comm _ _))
    (fun _ => by rw [norm_mul, Complex.norm_conj]) (fun _ => norm_mul _ _) ht) ?_
  intro r hr
  have ee : (fun z : Circle => conj ((z : ℂ) * r) * oppositePart f x) =
      (fun z : Circle => conj (z : ℂ) * r * oppositePart f x) := by
    funext z
    rw [map_mul, Complex.conj_ofReal]
  refine Eq.mpr (congrArg (fun g : Circle → ℂ =>
    ∃ (hd : Continuous g) (hn : ∀ z, g z ≠ 0), turn _ hd hn = -1) ee) ?_
  have hn (z : Circle) : conj (z : ℂ) ≠ 0 := by simp
  have hn' (z : Circle) := mul_ne_zero (hn z) (Complex.ofReal_ne_zero.mpr hr.ne')
  exact ⟨_, _, (turn_scale _ hn' ha).trans
    ((turn_scale _ hn (Complex.ofReal_ne_zero.mpr hr.ne')).trans turn_conj)⟩

end Monodromy
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Surface.Sphere
