import Papers.WP.Proof.Spectral.Cheeger.DensePerimeterBand
import Papers.WP.Proof.Geometry.HyperbolicMetric

/-! Signed distance to a genuine open cut side. The local slopes away from
its frontier use only one of the two distance functions. -/

noncomputable section
set_option autoImplicit false

namespace WP.Spectral.DenseCheeger

open Set Metric Filter MeasureTheory
open WP.Analysis.MetricRelaxation WP.Geometry.HyperbolicModel
open scoped ENNReal NNReal UpperHalfPlane MatrixGroups _root_.Topology

theorem orbitSurface_ball_isPreconnected
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] (p : OrbitSurface Γ) (r : ℝ) :
    IsPreconnected (ball p r) := by
  obtain ⟨z, rfl⟩ := OrbitSurface.projection_surjective Γ p
  rw [← OrbitSurface.image_ball_projection]
  let e : ℍ → ℂ := UpperHalfPlane.coe
  let B := ball z r
  have hpre : IsPreconnected (e '' B) := by
    rw [show e '' B = ball ↑(z.center r) (z.im * Real.sinh r) from UpperHalfPlane.image_coe_ball z r]
    exact isPreconnected_ball
  have he := UpperHalfPlane.isOpenEmbedding_coe
  have hB : IsPreconnected B := by
    have hi : Function.Injective e := he.injective
    have h := hpre.preimage_of_isOpenMap hi (show IsOpenMap e from he.isOpenMap)
      (image_subset_range e B)
    rwa [Set.preimage_image_eq _ hi] at h
  exact hB.image _ (OrbitSurface.continuous_projection Γ).continuousOn

variable {X : Type*} [MetricSpace X]

private theorem infDist_frontier_le_dist_of_crossing
    (hball : ∀ (x : X) (r : ℝ), IsPreconnected (ball x r)) {D : Set X} (hD : IsOpen D)
    {x y : X} (h : (x ∈ D ∧ y ∉ D) ∨ (y ∈ D ∧ x ∉ D)) :
    infDist x (frontier D) ≤ dist x y := by
  by_contra! hc
  let r := (dist x y + infDist x (frontier D)) / 2
  have hr : 0 < r := by dsimp [r]; linarith [dist_nonneg (x := x) (y := y)]
  have hx : x ∈ ball x r := mem_ball_self hr
  have hy : y ∈ ball x r := by rw [mem_ball, dist_comm]; dsimp [r]; linarith
  have hout : ball x r ⊆ (frontier D)ᶜ := by
    intro p hp hpD
    have hp' := (infDist_le_dist_of_mem hpD (x := x)).trans_lt
      (show dist x p < r by rwa [dist_comm, ← mem_ball])
    dsimp [r] at hp'
    linarith
  have heq : (frontier D)ᶜ = D ∪ interior Dᶜ := by
    rw [compl_frontier_eq_union_interior, hD.interior_eq]
  rw [heq] at hout
  have hd : D ∩ interior Dᶜ = ∅ :=
    disjoint_iff_inter_eq_empty.mp (disjoint_compl_right.mono_right interior_subset)
  have hsep := (isPreconnected_iff_subset_of_disjoint.mp (hball x r))
    D (interior Dᶜ) hD isOpen_interior hout (by rw [hd, inter_empty])
  have hnotD {p : X} (hp : p ∈ D) : p ∉ interior Dᶜ := fun hpc => interior_subset hpc hp
  rcases h with ⟨hxD, hyD⟩ | ⟨hyD, hxD⟩ <;> rcases hsep with hs | hs
  · exact hyD (hs hy)
  · exact hnotD hxD (hs hx)
  · exact hxD (hs hx)
  · exact hnotD hyD (hs hy)

def signedCutDistance (D : Set X) (x : X) : ℝ := infDist x Dᶜ - infDist x D

theorem signedCutDistance_lipschitz (D : Set X) : LipschitzWith 2 (signedCutDistance D) := by
  unfold signedCutDistance
  rw [← one_add_one_eq_two]
  exact (lipschitz_infDist_pt Dᶜ).sub (lipschitz_infDist_pt D)

theorem signedCutDistance_pos_iff {D : Set X} (hD : IsOpen D) (hDc : Dᶜ.Nonempty) (x : X) :
    0 < signedCutDistance D x ↔ x ∈ D := by
  by_cases hx : x ∈ D
  · constructor
    · exact fun _ => hx
    · intro _
      rw [signedCutDistance, infDist_zero_of_mem hx, sub_zero]
      exact (hD.isClosed_compl.notMem_iff_infDist_pos hDc).mp (by simpa using hx)
  · constructor
    · intro h
      rw [signedCutDistance, infDist_zero_of_mem (show x ∈ Dᶜ from hx), zero_sub] at h
      exact False.elim ((not_lt_of_ge (neg_nonpos.mpr infDist_nonneg)) h)
    · exact fun h => (hx h).elim

theorem signedCutDistance_eq_zero_iff {D : Set X} (hD : IsOpen D)
    (hDne : D.Nonempty) (hDc : Dᶜ.Nonempty) (x : X) :
    signedCutDistance D x = 0 ↔ x ∈ frontier D := by
  by_cases hx : x ∈ D
  · have hp := (signedCutDistance_pos_iff hD hDc x).mpr hx
    have hnot : x ∉ frontier D := by rw [hD.frontier_eq]; exact fun h => h.2 hx
    simp [hp.ne', hnot]
  · rw [hD.frontier_eq, signedCutDistance, infDist_zero_of_mem (show x ∈ Dᶜ from hx),
      zero_sub, neg_eq_zero]
    change infDist x D = 0 ↔ x ∈ closure D ∧ x ∉ D
    rw [and_iff_left hx]
    exact (mem_closure_iff_infDist_zero hDne).symm

theorem infDist_frontier_le_abs_signedCutDistance
    (hball : ∀ (x : X) (r : ℝ), IsPreconnected (ball x r))
    {D : Set X} (hD : IsOpen D) (hDne : D.Nonempty) (hDc : Dᶜ.Nonempty) (x : X) :
    infDist x (frontier D) ≤ |signedCutDistance D x| := by
  by_cases hx : x ∈ D
  · rw [signedCutDistance, infDist_zero_of_mem hx, sub_zero, abs_of_nonneg infDist_nonneg]
    apply (le_infDist hDc).mpr
    intro y hy
    exact infDist_frontier_le_dist_of_crossing hball hD (Or.inl ⟨hx, hy⟩)
  · rw [signedCutDistance, infDist_zero_of_mem (show x ∈ Dᶜ from hx), zero_sub, abs_neg,
      abs_of_nonneg infDist_nonneg]
    apply (le_infDist hDne).mpr
    intro y hy
    exact infDist_frontier_le_dist_of_crossing hball hD (Or.inr ⟨hy, hx⟩)

private theorem localSlope_le_of_germ_one_lipschitz {f g : X → ℝ} {x : X}
    (hg : LipschitzWith 1 g) (he : f =ᶠ[𝓝 x] g) : localSlope f x ≤ 1 := by
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp he
  unfold localSlope
  refine (iInf_le _ ⟨r, hr⟩).trans (iSup_le fun y => ?_)
  have hd : 0 < dist y.val x := dist_pos.mpr y.property.1
  rw [hball y.property.2, he.eq_of_nhds]
  rw [← ENNReal.ofReal_one]
  apply ENNReal.ofReal_le_ofReal
  rw [div_le_iff₀ hd, one_mul]
  simpa only [Real.dist_eq, NNReal.coe_one, one_mul] using hg.dist_le_mul y.val x

theorem localSlope_signedCutDistance_le {D : Set X} (hD : IsOpen D) {x : X}
    (hx : x ∉ frontier D) : localSlope (signedCutDistance D) x ≤ 1 := by
  by_cases h : x ∈ D
  · apply localSlope_le_of_germ_one_lipschitz (lipschitz_infDist_pt Dᶜ)
    filter_upwards [hD.mem_nhds h] with y hy
    rw [signedCutDistance, infDist_zero_of_mem hy, sub_zero]
  · have hx' : x ∈ (closure D)ᶜ := by
      intro hcl
      exact hx (show x ∈ frontier D from hD.frontier_eq.symm ▸ ⟨hcl, h⟩)
    apply localSlope_le_of_germ_one_lipschitz (lipschitz_infDist_pt D).neg
    filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hx'] with y hy
    have hy' : y ∈ Dᶜ := fun hm => hy (subset_closure hm)
    rw [signedCutDistance, infDist_zero_of_mem hy', zero_sub]
    rfl

end WP.Spectral.DenseCheeger
