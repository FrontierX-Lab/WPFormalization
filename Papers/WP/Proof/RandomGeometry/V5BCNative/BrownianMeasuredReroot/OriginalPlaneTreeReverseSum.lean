import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeReverseCost

/-! Fix the entrance once, uniformly over all scales and all desired
relative errors. -/

noncomputable section
set_option autoImplicit false
namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width

def entrance (n : ℕ) : ℕ := Classical.choose (exists_nat_gt (64 / bonus n))

theorem entrance_bound (n : ℕ) : 4 / ((entrance n : ℝ) + 2) ≤ bonus n / 16 := by
  have h : 64 / bonus n < (entrance n : ℝ) :=
    Classical.choose_spec (exists_nat_gt (64 / bonus n))
  rw [div_le_iff₀ (by positivity)]
  linarith only [(div_lt_iff₀ (bonus_pos n)).mp h, bonus_pos n]

theorem scan_depth_bound {h b : ℤ} {n H : ℕ} (hh : 0 < h) (hb : 0 ≤ b)
    (hH : 64 * (H : ℝ) ≤ bonus n * ((b : ℝ) + 1) ^ 2) :
    ((H : ℝ) * hitMass b + 4 / ((entrance n : ℝ) + 2)) * hitMass h ≤
      bonus n / (2 * (h : ℝ) ^ 2) := by
  have h₀ : (0 : ℝ) < h := by exact_mod_cast hh
  have h₁ : (0 : ℝ) ≤ b := by exact_mod_cast hb
  have hp := bonus_pos n
  have hl : (H : ℝ) * hitMass b ≤ bonus n / 16 := by
    rw [hit_formula hb, ← mul_div_assoc, div_le_iff₀ (by positivity)]
    linarith only [hH, mul_pos hp (show 0 < (b : ℝ) + 1 by positivity)]
  have hr : hitMass h ≤ 4 / (h : ℝ) ^ 2 := by
    rw [hit_formula hh.le]
    gcongr
    nlinarith
  refine (mul_le_mul (add_le_add hl (entrance_bound n)) hr (hit_nonneg h) (by positivity)).trans ?_
  exact le_of_eq (by ring_nf)

theorem smooth_mass {K R H : ℕ} {D b : ℤ}
    (hK : 10 ^ 100 ≤ K) (hR : 0 < R) (hD : (K : ℤ) * R ≤ D)
    (hA : D ≤ 5000 * band K R) (ps : List ℤ) (hp : ∀ p ∈ ps, legal K R p)
    (hd : band K R + entrance ps.length + H ≤ D)
    (hb : 0 ≤ b) (hH : 64 * (H : ℝ) ≤ bonus ps.length * ((b : ℝ) + 1) ^ 2) :
    ∃ F : Finset Forest, (∀ t ∈ F, Ascent K R D ps 0 t ∧
      smoothScan t 0 (-(entrance ps.length : ℤ) - 1) (-(entrance ps.length : ℤ) - H) b) ∧
      bonus ps.length / (2 * (band K R : ℝ) ^ 2) ≤ ∑ t ∈ F, treeWeight t := by
  classical
  let T := entrance ps.length
  let P := fun t => smoothScan t 0 (-(T : ℤ) - 1) (-(T : ℤ) - H) b
  obtain ⟨F, hf, ha⟩ := assembly_mass hK hR hD hA ps hp
  have hh : 0 < band K R := lt_of_lt_of_le (by norm_num) (band_large hK hR)
  have hi := rough_cost hh.le T H hd (F.filter fun t => ¬P t) (by
    intro t ht
    obtain ⟨ht, ht'⟩ := Finset.mem_filter.mp ht
    exact ⟨(hf _ ht).hits, ht'⟩)
  have he := hi.trans (scan_depth_bound hh hb hH)
  have hz := mul_nonneg (by positivity : (0 : ℝ) ≤ 4 / ((T : ℝ) + H + 2))
    (hit_nonneg (band K R))
  refine ⟨F.filter P, ?_, ?_⟩
  · intro t ht
    obtain ⟨ht, ht'⟩ := Finset.mem_filter.mp ht
    exact ⟨hf t ht, ht'⟩
  · rw [← Finset.sum_filter_add_sum_filter_not F P] at ha
    rw [mul_comm (2 : ℝ), div_mul_eq_div_div] at he ⊢
    linarith only [he, ha, hz]

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width
