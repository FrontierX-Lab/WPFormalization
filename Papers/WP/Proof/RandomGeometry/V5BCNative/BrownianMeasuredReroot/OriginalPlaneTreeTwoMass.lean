import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeTwoForest

/-! Protect the entrance and interchange the two poles, preserving tree weight. -/

noncomputable section
set_option autoImplicit false
namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width.Flux
open FiniteLabelledContour

def payment (n : ℕ) : ℝ := treeWeight (steps (margin n)) / 288 * bonus n

theorem payment_pos (n : ℕ) : 0 < payment n :=
  mul_pos (div_pos (treeWeight_pos _) (by norm_num)) (bonus_pos n)

variable {K R H Q : ℕ} {D : ℤ}

theorem swap_pair_mass (hK : 10 ^ 100 ≤ K) (hR : 0 < R) (hD : (K : ℤ) * R ≤ D)
    (hA : D ≤ 5000 * band K R) (ps : List ℤ) (hp : ∀ p ∈ ps, legal K R p)
    (hd : band K R + H ≤ D) (hq : Q ≤ H) (hT : margin ps.length + 2 ≤ K * R)
    (hQ : K * R ≤ Q) :
    let T := margin ps.length
    ∃ F : Finset Forest, (∀ v ∈ F, ∃ t, Reversal v t ∧ Ascent K R D ps 0 t ∧
      Flat t 0 (-1) (-(H : ℤ)) (T + 1) ∧ Flat t 0 (-1) (-(Q : ℤ)) (T + 1)) ∧
      payment ps.length / (band K R : ℝ) ^ 2 ≤ ∑ v ∈ F, treeWeight v := by
  classical
  intro T
  obtain ⟨F, hf, ha⟩ := pair_mass hK hR hD hA ps hp hd hq (by omega)
  obtain ⟨G, hg, he⟩ := swap_mass (F.image (protect T)) (by
    intro t ht
    obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp ht
    exact ⟨_, rfl⟩)
  refine ⟨G, ?_, ?_⟩
  · intro v hv
    obtain ⟨t, ht, hr⟩ := hg v hv
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp ht
    obtain ⟨has, h₁, h₂⟩ := hf u hu
    have ht' : (T : ℤ) + 2 ≤ K * (R : ℤ) := by unfold T; omega
    exact ⟨_, hr, protect_ascent has ht', protect_flat (by omega) h₁, protect_flat (by omega) h₂⟩
  rw [← he, Finset.sum_image (protect_inj T).injOn]
  simp only [protect_weight, ← Finset.mul_sum]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left ha
    (div_nonneg (treeWeight_pos (steps T)).le (by norm_num : (0 : ℝ) ≤ 144)))
  unfold payment T
  exact le_of_eq (by ring_nf)

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width.Flux
