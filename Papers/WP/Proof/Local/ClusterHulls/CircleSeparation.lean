import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Papers.WP.Proof.Geometry.ActualFiniteCutKleinConvexity

/-! Two elementary separation facts for connected subsets of the ideal circle. -/

noncomputable section
set_option autoImplicit false
open Set
open scoped ComplexConjugate

namespace WP.V5.Local.ClusterHulls

open WP.Geometry.HyperbolicModel.FiniteCut

private theorem unit_real_eq {w : ℂ} (hw : ‖w‖ = 1) (hi : w.im = 0) :
    w = 1 ∨ w = -1 := by
  have h := Complex.sq_norm_sub_sq_re w
  rw [hw, hi] at h
  have hsq : w.re ^ 2 = 1 := by nlinarith only [h]
  have hz : (w.re - 1) * (w.re + 1) = 0 := by nlinarith only [hsq]
  rcases mul_eq_zero.mp hz with hr | hr
  · exact Or.inl (Complex.ext (by simp; linarith) (by simpa using hi))
  · exact Or.inr (Complex.ext (by simp; linarith) (by simpa using hi))

private theorem unit_exp_arg {w : ℂ} (hw : ‖w‖ = 1) :
    Complex.exp ((w.arg : ℂ) * Complex.I) = w := by
  simpa only [hw, Complex.ofReal_one, one_mul] using Complex.norm_mul_exp_arg_mul_I w

/-- A preconnected subset that misses a point of the unit circle and
has no antipodal pair is contained in a closed semicircle. -/
theorem hemisphere_of_no_antipodes {S : Set ℂ} (hS : IsPreconnected S)
    (hunit : ∀ w ∈ S, ‖w‖ = 1) {p : ℂ} (hp : ‖p‖ = 1) (hpS : p ∉ S)
    (hanti : ∀ w ∈ S, -w ∉ S) :
    ∃ v : ℂ, ‖v‖ = 1 ∧ ∀ w ∈ S, 0 ≤ (v * w).re := by
  rcases S.eq_empty_or_nonempty with rfl | hS'
  · exact ⟨1, norm_one, by simp⟩
  let ρ : ℂ := -conj p
  have hρ : ‖ρ‖ = 1 := by simp [ρ, hp]
  have hρ' : ρ ≠ 0 := by rintro h; simp [h] at hρ
  have hρp : ρ * p = -1 := by
    rw [show ρ * p = -(p * conj p) by simp [ρ, mul_comm], Complex.mul_conj', hp]
    norm_num
  let U := (fun w : ℂ => ρ * w) '' S
  have hU : IsPreconnected U := hS.image _ ((continuous_const.mul continuous_id).continuousOn)
  have hU' : U.Nonempty := hS'.image _
  have hUunit (w : ℂ) (hw : w ∈ U) : ‖w‖ = 1 := by
    obtain ⟨x, hx, rfl⟩ := hw
    rw [norm_mul, hρ, hunit x hx, mul_one]
  have hUp : -1 ∉ U := by
    rintro ⟨x, hx, h⟩
    have he : ρ * x = ρ * p := h.trans hρp.symm
    exact hpS ((mul_left_cancel₀ hρ' he) ▸ hx)
  have hUanti (w : ℂ) (hw : w ∈ U) : -w ∉ U := by
    obtain ⟨x, hx, rfl⟩ := hw
    rintro ⟨y, hy, h⟩
    have he : ρ * y = ρ * -x := by simpa only [mul_neg] using h
    exact hanti x hx ((mul_left_cancel₀ hρ' he) ▸ hy)
  have hslit : U ⊆ Complex.slitPlane := by
    intro w hw
    rw [Complex.mem_slitPlane_iff]
    by_cases hi : w.im = 0
    · left
      rcases unit_real_eq (hUunit w hw) hi with rfl | rfl
      · norm_num
      · exact (hUp hw).elim
    · exact Or.inr hi
  have hwide (x y : ℂ) (hx : x ∈ U) (hy : y ∈ U) : y.arg - x.arg ≤ Real.pi := by
    by_contra h
    have hlt : Real.pi < y.arg - x.arg := lt_of_not_ge h
    have harm : x.arg + Real.pi ∈ Icc x.arg y.arg :=
      ⟨by linarith only [Real.pi_pos], by linarith⟩
    obtain ⟨z, hz, he⟩ := hU.intermediate_value hx hy
      (Complex.continuousOn_arg.mono hslit) harm
    have hza : z = -x := by
      calc
        z = Complex.exp ((z.arg : ℂ) * Complex.I) := (unit_exp_arg (hUunit z hz)).symm
        _ = Complex.exp ((x.arg : ℂ) * Complex.I) * Complex.exp (Real.pi * Complex.I) := by
          rw [he, Complex.ofReal_add, add_mul, Complex.exp_add]
        _ = -x := by rw [unit_exp_arg (hUunit x hx), Complex.exp_pi_mul_I, mul_neg_one]
    exact hUanti x hx (hza ▸ hz)
  let V := Complex.arg '' U
  have hV : V.Nonempty := hU'.image _
  have hVlow : BddBelow V := ⟨-Real.pi, by
    rintro _ ⟨w, _, rfl⟩
    exact (Complex.neg_pi_lt_arg w).le⟩
  let θ := sInf V + Real.pi / 2
  have hθ (w : ℂ) (hw : w ∈ U) : w.arg - θ ∈ Icc (-(Real.pi / 2)) (Real.pi / 2) := by
    have hl : sInf V ≤ w.arg := csInf_le hVlow ⟨w, hw, rfl⟩
    have hu : w.arg - Real.pi ≤ sInf V := le_csInf hV (by
      rintro _ ⟨y, hy, rfl⟩
      have := hwide y w hy hw
      linarith)
    exact ⟨by dsimp [θ]; linarith, by dsimp [θ]; linarith⟩
  let v := Complex.exp ((-θ : ℝ) * Complex.I)
  refine ⟨v * ρ, by rw [norm_mul, Complex.norm_exp_ofReal_mul_I, hρ, mul_one], ?_⟩
  intro w hw
  have hUmem : ρ * w ∈ U := ⟨w, hw, rfl⟩
  have hre : (v * (ρ * w)).re = Real.cos ((ρ * w).arg - θ) := by
    conv_lhs => rw [← unit_exp_arg (hUunit (ρ * w) hUmem)]
    rw [show v * Complex.exp (((ρ * w).arg : ℂ) * Complex.I) =
        Complex.exp ((((ρ * w).arg - θ : ℝ) : ℂ) * Complex.I) by
      dsimp only [v]
      rw [← Complex.exp_add]
      push_cast
      congr 1
      ring]
    exact Complex.exp_ofReal_mul_I_re _
  rw [mul_assoc, hre]
  exact Real.cos_nonneg_of_mem_Icc (hθ _ hUmem)

/-- A preconnected subset disjoint from both ends of a diameter occupies
one side of that diameter. -/
theorem hemisphere_of_avoids_antipodes {S : Set ℂ} (hS : IsPreconnected S)
    (hunit : ∀ w ∈ S, ‖w‖ = 1) {p : ℂ} (hp : ‖p‖ = 1)
    (hpS : p ∉ S) (hp'S : -p ∉ S) :
    ∃ v : ℂ, ‖v‖ = 1 ∧ ∀ w ∈ S, 0 ≤ (v * w).re := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · exact ⟨1, norm_one, by simp⟩
  have hp' : conj p ≠ 0 := by
    intro h
    have := Complex.norm_conj p
    simp [h, hp] at this
  have hconj : conj p * p = 1 := by rw [mul_comm, Complex.mul_conj', hp]; norm_num
  let f : ℂ → ℝ := fun w => (conj p * w).im
  have hcont : ContinuousOn f S := (Complex.continuous_im.comp (continuous_const.mul continuous_id)).continuousOn
  have hne (w : ℂ) (hw : w ∈ S) : f w ≠ 0 := by
    intro hw'
    have hn : ‖conj p * w‖ = 1 := by rw [norm_mul, Complex.norm_conj, hp, hunit w hw, mul_one]
    rcases unit_real_eq hn hw' with e | e
    · have hwP : w = p := mul_left_cancel₀ hp' (e.trans hconj.symm)
      exact hpS (hwP ▸ hw)
    · have hneg : conj p * -p = -1 := by rw [mul_neg,hconj]
      have hwP : w = -p := mul_left_cancel₀ hp' (e.trans hneg.symm)
      exact hp'S (hwP ▸ hw)
  rcases lt_or_gt_of_ne (hne x hx) with hneg | hpos
  · refine ⟨Complex.I * conj p, by rw [norm_mul, Complex.norm_I, Complex.norm_conj, hp, mul_one], ?_⟩
    intro w hw
    have h := ((same_strict_sign hS f hcont hne x w hx hw).resolve_left
      (fun h => (not_lt_of_ge hneg.le) h.1)).2
    have he : ((Complex.I * conj p) * w).re = -f w := by
      rw [mul_assoc]
      simp [Complex.mul_re, f]
    rw [he]
    exact (neg_pos.mpr h).le
  · refine ⟨-(Complex.I * conj p), by rw [norm_neg, norm_mul, Complex.norm_I, Complex.norm_conj, hp, mul_one], ?_⟩
    intro w hw
    have h := ((same_strict_sign hS f hcont hne x w hx hw).resolve_right
      (fun h => (not_lt_of_ge hpos.le) h.1)).2
    have he : (-(Complex.I * conj p) * w).re = f w := by
      rw [neg_mul, mul_assoc]
      simp [Complex.mul_re, f]
    rw [he]
    exact h.le

end WP.V5.Local.ClusterHulls
