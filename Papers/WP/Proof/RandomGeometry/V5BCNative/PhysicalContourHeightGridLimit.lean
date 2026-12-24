import Papers.WP.Proof.RandomGeometry.V5BCNative.PhysicalContourHeightGrid

/-! Uniform convergence of the original normalized heights makes
strict limiting height brackets into two exact visits of one vertex. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
open Set Filter
open scoped unitInterval Topology

namespace WP.V5.Brownian.BC

open Common

private theorem spineSteps_tendsto_atTop (tree : ℕ → StrictFiniteTree 0)
    (hSize : Tendsto (fun n => (tree n).val.1.numLeaves) atTop atTop) :
    Tendsto (fun n => (finiteContourOppositeVisits (tree n).val).length) atTop atTop := by
  apply tendsto_atTop.2
  intro k
  filter_upwards [tendsto_atTop.1 hSize (k+1)] with n hn
  rw [finiteContourOppositeVisits_length,finiteContourEdgeVisits_length]
  omega

private theorem eventually_exists_spine_time_Ioo (tree : ℕ → StrictFiniteTree 0)
    (hSize : Tendsto (fun n => (tree n).val.1.numLeaves) atTop atTop)
    (a b : I) (hab : a < b) :
    ∀ᶠ n in atTop, ∃ (i : ℕ) (hi : i ≤ (finiteContourOppositeVisits (tree n).val).length),
      a < finiteOriginIndexedSpineTime (tree n) i hi ∧ finiteOriginIndexedSpineTime (tree n) i hi < b := by
  have hd : 0 < (b:ℝ)-(a:ℝ) := sub_pos.mpr hab
  obtain ⟨k,hk⟩ := exists_nat_gt (1/((b:ℝ)-(a:ℝ)))
  filter_upwards [tendsto_atTop.1 (spineSteps_tendsto_atTop tree hSize) k] with n hn
  apply finiteOrigin_exists_spine_time_Ioo
  exact (div_lt_iff₀ hd).mp (hk.trans_le (Nat.cast_le.mpr hn))

private theorem finiteOriginIndexedSpineTime_le_iff {t : StrictFiniteTree 0} {i j : ℕ}
    (hi : i ≤ (finiteContourOppositeVisits t.val).length)
    (hj : j ≤ (finiteContourOppositeVisits t.val).length) :
    finiteOriginIndexedSpineTime t i hi ≤ finiteOriginIndexedSpineTime t j hj ↔ i ≤ j := by
  have hD : (0:ℝ) < (finiteContourOppositeVisits t.val).length := by
    exact_mod_cast finiteContourOppositeVisits_length_pos t.val
  change (i:ℝ)/(finiteContourOppositeVisits t.val).length ≤
    (j:ℝ)/(finiteContourOppositeVisits t.val).length ↔ i ≤ j
  rw [div_le_div_iff_of_pos_right hD,Nat.cast_le]

/-- In a strict height bracket, all central visits lie above both
outer visits. Uniform convergence yields exact same-vertex occurrences
in the two prescribed ordered windows of the opposite contour. -/
theorem eventually_original_spine_same_vertex_visits_of_height_brackets
    (tree : ℕ → StrictFiniteTree 0)
    (hSize : Tendsto (fun n => (tree n).val.1.numLeaves) atTop atTop)
    (profile : C(I,ℝ))
    (hHeight : Tendsto (fun n => reverseContourClock (finiteNormalizedContourHeight (tree n).val)) atTop (𝓝 profile))
    (a₀ a₁ p₀ p₁ q₀ q₁ b₀ b₁ : I)
    (ha : a₀ < a₁) (hap : a₁ ≤ p₀) (hp : p₀ < p₁) (hpq : p₁ ≤ q₀)
    (hq : q₀ < q₁) (hqb : q₁ ≤ b₀) (hb : b₀ < b₁)
    (c ρ : ℝ) (hρ : 0 < ρ)
    (hLowA : ∀ x ∈ Ioo a₀ a₁, profile x ≤ c-ρ)
    (hLowB : ∀ x ∈ Ioo b₀ b₁, profile x ≤ c-ρ)
    (hHigh : ∀ x ∈ Icc p₀ q₁, c+ρ ≤ profile x) :
    ∀ᶠ n in atTop,
      ∃ (i j : ℕ) (hi : i ≤ (finiteContourOppositeVisits (tree n).val).length)
        (hj : j ≤ (finiteContourOppositeVisits (tree n).val).length),
        finiteOriginIndexedSpineTime (tree n) i hi ∈ Ioo a₀ p₁ ∧
        finiteOriginIndexedSpineTime (tree n) j hj ∈ Ioo q₀ b₁ ∧
        finiteOriginIndexedSpineVertex (tree n) i = finiteOriginIndexedSpineVertex (tree n) j := by
  filter_upwards [eventually_exists_spine_time_Ioo tree hSize a₀ a₁ ha,
    eventually_exists_spine_time_Ioo tree hSize p₀ p₁ hp,
    eventually_exists_spine_time_Ioo tree hSize q₀ q₁ hq,
    eventually_exists_spine_time_Ioo tree hSize b₀ b₁ hb,
    hHeight.eventually (Metric.ball_mem_nhds profile hρ)] with n hA hP hQ hB hApprox
  let t := tree n
  let D := (finiteContourOppositeVisits t.val).length
  let H := finiteOriginIndexedSpineDepth t
  let S := Real.sqrt ((t.val.1.numLeaves:ℝ)+1)
  have hS : 0 < S := Real.sqrt_pos.2 (by positivity)
  let g (k : ℕ) (hk : k ≤ D) := finiteOriginIndexedSpineTime t k hk
  obtain ⟨a,haD,haL,haR⟩ := hA
  obtain ⟨p,hpD,hpL,hpR⟩ := hP
  obtain ⟨q,hqD,hqL,hqR⟩ := hQ
  obtain ⟨b,hbD,hbL,hbR⟩ := hB
  have hAP : a ≤ p := (finiteOriginIndexedSpineTime_le_iff haD hpD).mp
    (haR.le.trans (hap.trans hpL.le))
  have hPQ : p ≤ q := (finiteOriginIndexedSpineTime_le_iff hpD hqD).mp
    (hpR.le.trans (hpq.trans hqL.le))
  have hQB : q ≤ b := (finiteOriginIndexedSpineTime_le_iff hqD hbD).mp
    (hqR.le.trans (hqb.trans hbL.le))
  have hError (k : ℕ) (hk : k ≤ D) : |(H k:ℝ)/S - profile (g k hk)| < ρ := by
    have hh : dist (reverseContourClock (finiteNormalizedContourHeight t.val)) profile < ρ := hApprox
    have hDist := (ContinuousMap.dist_apply_le_dist (g k hk)).trans_lt hh
    rw [reverseContourClock_finiteNormalizedContourHeight_at_spine_time,Real.dist_eq] at hDist
    exact hDist
  have hBoundA : (H a:ℝ)/S < c := by
    have h := (abs_lt.mp (hError a haD)).2
    have hA' := hLowA (g a haD) ⟨haL,haR⟩
    linarith only [h,hA']
  have hBoundB : (H b:ℝ)/S < c := by
    have h := (abs_lt.mp (hError b hbD)).2
    have hB' := hLowB (g b hbD) ⟨hbL,hbR⟩
    linarith only [h,hB']
  let d := max (H a) (H b)+1
  have hCentral (k : ℕ) (hpk : p ≤ k) (hkq : k ≤ q) : d ≤ H k := by
    have hk : k ≤ D := hkq.trans hqD
    have hL := (finiteOriginIndexedSpineTime_le_iff hpD hk).mpr hpk
    have hR := (finiteOriginIndexedSpineTime_le_iff hk hqD).mpr hkq
    have he := hHigh (g k hk) ⟨hpL.le.trans hL,hR.trans hqR.le⟩
    have hBound : c < (H k:ℝ)/S := by linarith only [(abs_lt.mp (hError k hk)).1,he]
    have hAk : H a < H k := Nat.cast_lt.mp
      ((div_lt_div_iff_of_pos_right hS).mp (hBoundA.trans hBound))
    have hBk : H b < H k := Nat.cast_lt.mp
      ((div_lt_div_iff_of_pos_right hS).mp (hBoundB.trans hBound))
    exact Nat.succ_le_of_lt (max_lt hAk hBk)
  have hAd : H a < d := (le_max_left _ _).trans_lt (Nat.lt_succ_self _)
  have hBd : H b < d := (le_max_right _ _).trans_lt (Nat.lt_succ_self _)
  obtain ⟨i,j,hai,hip,hqj,hjb,_,_,hSame⟩ :=
    finiteOrigin_exists_same_vertex_between_depth_crossings t a p q b d hAP hPQ hQB hbD hAd hBd hCentral
  have hiD : i ≤ D := hip.trans (hpD)
  have hjD : j ≤ D := hjb.le.trans hbD
  refine ⟨i,j,hiD,hjD,⟨?_,?_⟩,⟨?_,?_⟩,hSame⟩
  · exact haL.trans_le ((finiteOriginIndexedSpineTime_le_iff haD hiD).mpr hai.le)
  · exact ((finiteOriginIndexedSpineTime_le_iff hiD hpD).mpr hip).trans_lt hpR
  · exact hqL.trans_le ((finiteOriginIndexedSpineTime_le_iff hqD hjD).mpr hqj)
  · exact ((finiteOriginIndexedSpineTime_le_iff hjD hbD).mpr hjb.le).trans_lt hbR

end WP.V5.Brownian.BC
