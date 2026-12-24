import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeReverseGood

/-! Controlled first descent, the prescribed ordered obstructions and a
single zero edge at the root all hold on the same positive-mass family. -/

noncomputable section
set_option autoImplicit false
namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width

variable {K R H : ℕ} {D b : ℤ} {ps : List ℤ}

theorem protect_ascent {t : Forest} {T : ℕ} (ht : Ascent K R D ps 0 t)
    (hT : (T : ℤ) + 2 ≤ K * (R : ℤ)) : Ascent K R D ps 0 (protect T t) := by
  have hs : safe K R 0 (steps T) := by rw [safe, steps_floor]; omega
  have hr : safe K R 0 .nil := by rw [safe, floorLabel]; omega
  have hx : -((K : ℤ) * R / 2) < 0 ∧ 0 < 4 * band K R := by
    rw [band, mul_assoc]
    omega
  apply Ascent.step hx hr hr
  rw [horizontal]
  apply Ascent.step hx hs hr
  rw [horizontal]
  exact ht

def reward (n : ℕ) : ℝ := treeWeight (steps (entrance n)) / 288 * bonus n

theorem reward_pos (n : ℕ) : 0 < reward n :=
  mul_pos (div_pos (treeWeight_pos _) (by norm_num)) (bonus_pos n)

theorem reverse_mass (hK : 10 ^ 100 ≤ K) (hR : 0 < R) (hD : (K : ℤ) * R ≤ D)
    (hA : D ≤ 5000 * band K R) (ps : List ℤ) (hp : ∀ p ∈ ps, legal K R p)
    (hd : band K R + entrance ps.length + H ≤ D)
    (hT : (entrance ps.length : ℤ) + 2 ≤ K * (R : ℤ))
    (hb : 0 < b) (hH : 64 * (H : ℝ) ≤ bonus ps.length * ((b : ℝ) + 1) ^ 2) :
    ∃ F : Finset Forest, (∀ t ∈ F, Ascent K R D ps 0 t ∧ smoothScan t 0 (-1) (-(H : ℤ)) b ∧
      ∃ u, t = .node 1 u .nil) ∧
      reward ps.length / (band K R : ℝ) ^ 2 ≤ ∑ t ∈ F, treeWeight t := by
  classical
  let T := entrance ps.length
  obtain ⟨F, hf, ha⟩ := smooth_mass hK hR hD hA ps hp hd hb.le hH
  refine ⟨F.image (protect T), ?_, ?_⟩
  · intro t ht
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp ht
    obtain ⟨h₁, h₂⟩ := hf u hu
    refine ⟨protect_ascent h₁ hT, ?_, _, rfl⟩
    intro k hk
    exact protect_smooth hb h₂ k (by omega)
  · rw [Finset.sum_image (protect_inj T).injOn]
    simp only [protect_weight, ← Finset.mul_sum]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left ha
      (div_nonneg (treeWeight_pos (steps T)).le (by norm_num : (0 : ℝ) ≤ 144)))
    unfold reward T
    exact le_of_eq (by ring_nf)

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width
