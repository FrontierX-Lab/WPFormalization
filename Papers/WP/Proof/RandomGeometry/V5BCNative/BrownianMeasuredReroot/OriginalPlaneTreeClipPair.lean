import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeClipProtect

/-! A simultaneous pair of fixed-height bounds costs at most half of the supplied mass. -/

noncomputable section
set_option autoImplicit false
namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width.Flux
open FiniteLabelledContour

variable {K R H Q : ℕ} {D : ℤ}

theorem trim_pair_mass (hK : 10 ^ 100 ≤ K) (hR : 0 < R) (hD : (K : ℤ) * R ≤ D)
    (hm : 2000 * band K R ≤ D)
    (hA : D ≤ 5000 * band K R) (ps : List ℤ) (hp : ∀ p ∈ ps, legal K R p)
    (hd : band K R + H ≤ D) (hq : Q ≤ H) (hT : margin (ps.length + 1) ≤ Q) :
    let T := margin (ps.length + 1)
    ∃ F : Finset Forest, (∀ t ∈ F, bandAscent K R D ps 0 t ∧
      Flat t 0 (-(T : ℤ) - 1) (-(H : ℤ)) (T + 1) ∧
      Flat t 0 (-(T : ℤ) - 1) (-(Q : ℤ)) (T + 1)) ∧
      bonus (ps.length + 1) / (2 * (band K R : ℝ) ^ 2) ≤ ∑ t ∈ F, treeWeight t := by
  classical
  intro T
  let P := fun t => Flat t 0 (-(T : ℤ) - 1) (-(H : ℤ)) (T + 1)
  let S := fun t => Flat t 0 (-(T : ℤ) - 1) (-(Q : ℤ)) (T + 1)
  obtain ⟨F, hf, ha⟩ := assembly_mass hK hR hD hm hA ps hp
  have hh : 0 < band K R := lt_of_lt_of_le (by norm_num) (band_large hK hR)
  have hi := abnormal_cost (ps.length + 1) H hh (hT.trans hq) hd (F.filter fun t => ¬P t) (by
    intro t ht
    obtain ⟨ht, ht'⟩ := Finset.mem_filter.mp ht
    exact ⟨(hf _ ht).1.hits, ht'⟩)
  have hj := abnormal_cost (ps.length + 1) Q hh hT (by omega : band K R + Q ≤ D)
    ((F.filter P).filter fun t => ¬S t) (by
      intro t ht
      obtain ⟨ht, ht'⟩ := Finset.mem_filter.mp ht
      exact ⟨(hf _ (Finset.mem_filter.mp ht).1).1.hits, ht'⟩)
  refine ⟨(F.filter P).filter S, ?_, ?_⟩
  · intro t ht
    obtain ⟨ht, hs⟩ := Finset.mem_filter.mp ht
    obtain ⟨ht, hu⟩ := Finset.mem_filter.mp ht
    exact ⟨hf _ ht, hu, hs⟩
  rw [← Finset.sum_filter_add_sum_filter_not F P,
    ← Finset.sum_filter_add_sum_filter_not (F.filter P) S] at ha
  rw [mul_comm (4 : ℝ), div_mul_eq_div_div] at hi hj
  rw [mul_comm (2 : ℝ), div_mul_eq_div_div]
  linarith only [hi, hj, ha]

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width.Flux
