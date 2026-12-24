import Papers.WP.Proof.Analysis.Painleve.Borel.BorelRayL1

/-! Genuine third-order vanishing bounds for the fixed Borel function, first
on the disk and then with uniform exponential weight along each fixed ray. -/
noncomputable section
namespace WP.Analysis.PainleveBorel
open MeasureTheory

lemma H_tail_three_hasSum {p : ℂ} (hp : ‖p‖<1) :
    HasSum (fun n : ℕ => (coefficient (n+3):ℂ)*p^(n+3)) (H p) := by
  apply (hasSum_nat_add_iff 3 (f := fun n => (coefficient n:ℂ)*p^n)).mpr
  rcases coefficient_initial with ⟨h1,h2,_⟩
  simpa [Finset.sum_range_succ, coefficient_zero, h1, h2] using H_hasSum hp

lemma H_cubic_bound {p : ℂ} (hp : ‖p‖≤1/2) : ‖H p‖≤2*‖p‖^3 := by
  have hlt : ‖p‖<1 := by linarith
  have hg : HasSum (fun n : ℕ => ‖p‖^3*((1/2:ℝ)^n)) (2*‖p‖^3) := by
    simpa only [mul_comm] using hasSum_geometric_two.mul_left (‖p‖^3)
  apply (H_tail_three_hasSum hlt).norm_le_of_bounded hg
  intro n
  calc
    ‖(coefficient (n+3):ℂ)*p^(n+3)‖ ≤ ‖p‖^(n+3) := by
      rw [norm_mul, norm_pow]
      exact mul_le_of_le_one_left (by positivity) (coefficient_complex_norm_le_one (n+3))
    _ = ‖p‖^3*‖p‖^n := by rw [pow_add]; ring
    _ ≤ ‖p‖^3*((1/2:ℝ)^n) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hp n) (by positivity)

lemma slitBorelH_cubic_bound {p : ℂ} (hp : ‖p‖≤1/2) : ‖slitBorelH p‖≤2*‖p‖^3 := by
  rw [slitBorelH_eq_H (by linarith : ‖p‖<1)]
  exact H_cubic_bound hp

def rayCubicConstant (u : ℂ) : ℝ := 2+8*rayVolterraRadius (2/|u.im|)

lemma rayCubicConstant_pos {u : ℂ} (him : u.im≠0) : 0<rayCubicConstant u := by
  unfold rayCubicConstant rayVolterraRadius
  positivity

lemma slitBorelH_unitRay_cubic_exp_bound {u : ℂ} (hunit : ‖u‖=1) (him : u.im≠0)
    (t : ℝ) (ht : 0≤t) :
    ‖slitBorelH ((t:ℂ)*u)‖≤rayCubicConstant u*t^3*
      Real.exp (rayVolterraWeight (2/|u.im|)*t) := by
  have hr : 0<rayVolterraRadius (2/|u.im|) := by unfold rayVolterraRadius; positivity
  have hb : 0<rayVolterraWeight (2/|u.im|) := by unfold rayVolterraWeight; positivity
  have hp : ‖(t:ℂ)*u‖=t := by rw [norm_mul, Complex.norm_of_nonneg ht, hunit, mul_one]
  by_cases htSmall : t≤1/2
  · have hs := slitBorelH_cubic_bound (p := (t:ℂ)*u) (by rwa [hp])
    rw [hp] at hs
    apply hs.trans
    have hc : 2≤rayCubicConstant u := by unfold rayCubicConstant; linarith
    have he : 1≤Real.exp (rayVolterraWeight (2/|u.im|)*t) := Real.one_le_exp (mul_nonneg hb.le ht)
    calc
      2*t^3 ≤ rayCubicConstant u*t^3 := mul_le_mul_of_nonneg_right hc (by positivity)
      _ ≤ _ := le_mul_of_one_le_right (by positivity) he
  · apply (slitBorelH_unitRay_exp_bound hunit him t ht).trans
    apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
    have hc : 1/8≤t^3 := by
      have hn := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1/2) (le_of_not_ge htSmall) 3
      norm_num at hn
      exact hn
    unfold rayCubicConstant
    nlinarith

end WP.Analysis.PainleveBorel
