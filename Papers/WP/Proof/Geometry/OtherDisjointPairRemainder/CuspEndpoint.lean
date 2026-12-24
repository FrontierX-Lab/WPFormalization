import Papers.WP.Proof.Geometry.OtherDisjointPairRemainder.RealBounds
import Papers.WP.Proof.Coefficients.ClassifiedWeight.EndpointSimple
import Papers.WP.Proof.Geometry.ActualDenseSimpleL1.Volumes

/-! Appendix U.1, the nonleading part of the original two-simple-waist
moment. The physical orbit cover, cusp labels, and Jacobians are unchanged. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 0
open scoped Classical BigOperators ENNReal Topology
universe u v w z

namespace WP.V5.Stage1.OtherDisjointPairs
open Set Filter MeasureTheory WP.External WP.RandomGeometry WP.Critical WP.Critical.CutGraphOrbits
open WP.V5.Stage1.ClassifiedCoefficient WP.V5.Stage1.ClassifiedWeight
open WP.V5.Stage1.ActualBoundaryGraph WP.V5.Stage1.BoundaryGraph WP.V5.Stage1.GraphCoefficient

/-- Equation (U.3) controls the true volume of each physical two-edge
profile on its entire length box. The denominator is the same WP volume. -/
theorem actual_two_edge_profile_cusp_endpoint_bound (P : PsiTheory)
    (G : WeilPeterssonGeometry.{u,v} P) {Q a b c : ℕ}
    (S : CutSkeleton 2 Q) (R : CutVertexPartition Q a b c) (hS : S.Connected)
    (h1 : ∀ i, S.degree (R.oneVertex i) = 1)
    (h2 : ∀ i, S.degree (R.twoVertex i) = 2)
    (hQ : Q ≤ 3) (L : ℝ) (hL : 0 ≤ L) :
    ∃ C : ℝ, 0 < C ∧ ∀ (gs ns : ℕ → ℕ), Tendsto gs atTop atTop →
      Tendsto (fun j => (ns j : ℝ) / (gs j : ℝ)) atTop atTop →
      ∀ᶠ j in atTop, ∀ x : Fin 2 → ℝ, (∀ i, x i ∈ Icc (0 : ℝ) L) →
        (partitionVolume S R P G (gs j) (ns j) x / cuspVolume G (gs j) (ns j)) /
          (ns j : ℝ)^2 ≤ C * (gs j : ℝ)^(-(2-1-(a : ℝ)+c)) *
            (1-primitiveSaddleX (gs j) (ns j)/xCritical)^((6-3*(a : ℝ)-b)/2) := by
  have hp (i) : 1 ≤ stableDegrees S R i := S.degree_pos (by norm_num) hS (R.stableVertex i)
  have hSlots : (∑ i, stableDegrees S R i)+a+2*b=2*2 := by
    have h := R.degrees_sum (fun i => S.degree i) h1 h2
    have hd := S.sum_degree
    change (∑ i, S.degree (R.stableVertex i))+a+2*b=2*2
    omega
  have hQc : a+b+c≤2+1 := by rw [←R.components_eq]; exact hQ
  obtain ⟨K,hK,hBound⟩ := actual_simple_classified_weight_cusp_endpoint_bound P G
    2 a b c (Or.inr rfl) (stableDegrees S R) hp hSlots hQc 0 le_rfl
  refine ⟨Real.exp (2*L)*K, mul_pos (Real.exp_pos _) hK, ?_⟩
  intro gs ns hg hd
  have hn := WP.V5.DenseSimple.cusps_tendsto gs ns hg hd
  filter_upwards [hBound gs ns hg hd, hg.eventually_ge_atTop 3, hn.eventually_ge_atTop 1] with j hj hgj hnj
  intro x hx
  have hParent : WP.Stable (gs j) (ns j) := by unfold WP.Stable; omega
  have hDef :
      fixedGraphGenusDeficit 0 (2*2) 0 (a+b+c) 2 = 3-Q := by
    rw [←R.components_eq]
    exact two_edge_deficit Q
  have hDefLe : fixedGraphGenusDeficit 0 (2*2) 0 (a+b+c) 2 ≤ gs j := by
    rw [hDef]
    omega
  let W := actualSimpleClassifiedLabeledWeight P G 2 a b c (stableDegrees S R)
    (gs j) (ns j) (fun _ _ => 0) (fun _ _ => 0)
  have hW := hj (fun _ _ => 0) (fun _ _ => 0) (fun _ _ => ⟨le_rfl,le_rfl⟩)
    (fun _ _ => ⟨le_rfl,le_rfl⟩)
  have hWexact := actual_simple_classified_weight_coefficient P G 2 a b c
    (gs j) (ns j) (stableDegrees S R) hSlots hQc hDefLe hnj hParent
    (fun _ _ => 0) (fun _ _ => 0)
  rw [hDef] at hWexact
  have hV := partition_volume_majorant S R P G hS h1 h2 (gs j) (ns j)
    hgj hQ hnj x (fun i => (hx i).1)
  have hVW : partitionVolume S R P G (gs j) (ns j) x /
      cuspVolume G (gs j) (ns j) ≤ Real.exp (x 0+x 1)*W := by
    calc
      _ ≤ _ := hV
      _ = _ := by dsimp only [W]; rw [hWexact]; ring
  calc
    _ ≤ Real.exp (x 0+x 1) * (W/(ns j : ℝ)^2) := by
      rw [←mul_div_assoc]
      exact div_le_div_of_nonneg_right hVW (sq_nonneg _)
    _ ≤ Real.exp (2*L) * (W/(ns j : ℝ)^2) :=
      mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith [(hx 0).2,(hx 1).2]))
        (div_nonneg hW.1 (sq_nonneg _))
    _ ≤ _ := by
      simpa only [W, Nat.cast_ofNat, mul_assoc,show (3 : ℝ)*2=6 by norm_num] using
        mul_le_mul_of_nonneg_left hW.2 (Real.exp_nonneg (2*L))

private theorem profile_cusp_endpoint_nonstar (P : PsiTheory)
    (G : WeilPeterssonGeometry.{u,v} P) (I : GoodProfile) (L : ℝ) (hL : 0 ≤ L)
    (gs ns : ℕ → ℕ) (hg : Tendsto gs atTop atTop)
    (hd : Tendsto (fun j => (ns j : ℝ)/(gs j : ℝ)) atTop atTop) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ j in atTop,
      ∀ x : Fin 2 → ℝ, (∀ i, x i ∈ Icc (0 : ℝ) L) →
        (partitionVolume I.val.skeleton I.val.partition P G (gs j) (ns j) x /
          cuspVolume G (gs j) (ns j)) / (ns j : ℝ)^2 ≤ C / (gs j : ℝ) := by
  have hQ : I.val.Q ≤ 3 := by change (I.val.1 : ℕ) ≤ 3; omega
  obtain ⟨C,hC,hb⟩ := actual_two_edge_profile_cusp_endpoint_bound P G I.val.skeleton
    I.val.partition I.property.1 I.property.2.1 I.property.2.2.1 hQ L hL
  have hU := I.property.2.2.2
  have hQ' : I.val.u+I.val.v+I.val.w ≤ 3 := I.val.partition.components_eq ▸ hQ
  have hn := WP.V5.DenseSimple.cusps_tendsto gs ns hg hd
  refine ⟨C,hC,?_⟩
  filter_upwards [hb gs ns hg hd, hg.eventually_ge_atTop 1, hn.eventually_ge_atTop 2] with j hj hgj hnj
  intro x hx
  have hgR : (1 : ℝ) ≤ gs j := by exact_mod_cast hgj
  have hS := general_planar_saddle_mem (gs j) (ns j) hgj hnj
  have hE : 0 < 1-primitiveSaddleX (gs j) (ns j)/xCritical := by
    rw [sub_pos,div_lt_one WP.Analysis.xCritical_pos_parameter]
    exact hS.2
  have hE₁ : 1-primitiveSaddleX (gs j) (ns j)/xCritical ≤ 1 :=
    sub_le_self _ (div_nonneg hS.1.le WP.Analysis.xCritical_pos_parameter.le)
  have ha : (I.val.u : ℝ) ≤ I.val.w := by exact_mod_cast hU
  have hq : (I.val.u : ℝ)+I.val.v+I.val.w ≤ 3 := by exact_mod_cast hQ'
  have hc : (0 : ℝ) ≤ I.val.u := Nat.cast_nonneg _
  have hv : (0 : ℝ) ≤ I.val.v := Nat.cast_nonneg _
  have hB : 0 ≤ (6-3*(I.val.u : ℝ)-I.val.v)/2 := by linarith
  have hr : -((2 : ℝ)-1-(I.val.u : ℝ)+I.val.w) ≤ -1 := by linarith
  calc
    _ ≤ _ := hj x hx
    _ ≤ C*(gs j : ℝ)^(-1 : ℝ)*1 :=
      mul_le_mul (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hgR hr) hC.le)
        (Real.rpow_le_one hE.le hE₁ hB) (Real.rpow_nonneg hE.le _) (by positivity)
    _ = _ := by rw [mul_one, Real.rpow_neg_one, div_eq_mul_inv]

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} (T : MulticurveTopology.{u,v,w,z} G H)

theorem original_nonstar_two_edge_volume_endpoint_bound (gs ns : ℕ → ℕ)
    (hg : Tendsto gs atTop atTop)
    (hd : Tendsto (fun j => (ns j : ℝ)/(gs j : ℝ)) atTop atTop) (L : ℝ) (hL : 0 ≤ L) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ j in atTop, ∀ x : Fin 2 → ℝ,
      (∀ i, x i ∈ Icc (0 : ℝ) L) →
      ((∑ o : Orbit T (gs j) (ns j), (T.cut o.val).volumeProduct G x) /
        cuspVolume G (gs j) (ns j)) / (ns j : ℝ)^2 ≤ C / (gs j : ℝ) := by
  choose C hC hbound using fun I : GoodProfile => profile_cusp_endpoint_nonstar P G I L hL gs ns hg hd
  let D : ℝ := 1+∑ I : GoodProfile, C I
  have hD : 0 < D := add_pos_of_pos_of_nonneg one_pos <| Finset.sum_nonneg (fun I _ => (hC I).le)
  refine ⟨D,hD,?_⟩
  filter_upwards [hg.eventually_ge_atTop 3, Filter.eventually_all.mpr hbound] with j hgj hj
  intro x hx
  calc
    _ ≤ ((∑ I : GoodProfile, ∑ q ∈ profileOrbits T I (gs j) (ns j), (T.cut q.val).volumeProduct G x) /
        cuspVolume G (gs j) (ns j)) / (ns j : ℝ)^2 :=
      div_le_div_of_nonneg_right
        (div_le_div_of_nonneg_right (orbit_volume_sum_cover T hgj x) ENNReal.toReal_nonneg) (sq_nonneg _)
    _ = ∑ I : GoodProfile, ((∑ q ∈ profileOrbits T I (gs j) (ns j), (T.cut q.val).volumeProduct G x) /
        cuspVolume G (gs j) (ns j)) / (ns j : ℝ)^2 := by rw [Finset.sum_div, Finset.sum_div]
    _ ≤ ∑ I : GoodProfile, C I / (gs j : ℝ) := by
      apply Finset.sum_le_sum
      intro I _
      have hQ : I.val.Q ≤ 3 := by change (I.val.1 : ℕ) ≤ 3; omega
      have hsum := orbit_volume_sum_le P G T I.val.skeleton I.val.partition hgj hQ
        (profileOrbits T I (gs j) (ns j)) (fun o ho => (mem_profileOrbits T I (gs j) (ns j) o).mp ho) x
        (fun i => (hx i).1)
      exact (div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hsum ENNReal.toReal_nonneg)
        (sq_nonneg _)).trans (hj I x hx)
    _ ≤ D / (gs j : ℝ) := by rw [←Finset.sum_div]; exact div_le_div_of_nonneg_right (by dsimp [D]; linarith) (Nat.cast_nonneg _)

variable (MI : MirzakhaniIntegration G H T)

include MI in
/-- All nonleading disjoint pairs on the original WP space have integrable
signed length weights. Their normalized absolute moment is O(1/g) in U.1. -/
theorem original_nonstar_two_edge_wp_endpoint_bound (gs ns : ℕ → ℕ)
    (hg : Tendsto gs atTop atTop)
    (hd : Tendsto (fun j => (ns j : ℝ)/(gs j : ℝ)) atTop atTop)
    (L : ℝ) (hL : 0 ≤ L) (F : (Fin 2 → ℝ) → ℝ) (hF : Measurable F)
    (B : ℝ) (hFbox : ∀ x, (∀ i, x i ∈ Icc (0 : ℝ) L) → |F x| ≤ B) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ j in atTop,
      Integrable (fun X : G.Moduli (gs j) (ns j) (fun _ => 0) => weightedSum H T X L F)
        (wpProbability G (gs j) (ns j)) ∧
      (∫ X : G.Moduli (gs j) (ns j) (fun _ => 0), |weightedSum H T X L F|
        ∂wpProbability G (gs j) (ns j)) / (ns j : ℝ)^2 ≤ C/(gs j : ℝ) := by
  obtain ⟨K,hK,hv⟩ := original_nonstar_two_edge_volume_endpoint_bound T gs ns hg hd L hL
  have hB : 0 ≤ B := (abs_nonneg _).trans (hFbox (fun _ => 0) (fun _ => ⟨le_rfl,hL⟩))
  have hn := WP.V5.DenseSimple.cusps_tendsto gs ns hg hd
  let C : ℝ := B*K*(L^2/2)^2+1
  refine ⟨C,by dsimp only [C]; positivity,?_⟩
  filter_upwards [hg.eventually_ge_atTop 3, hn.eventually_ge_atTop 1, hv] with j hgj hnj hj
  have hnR : 0 < (ns j : ℝ) := by exact_mod_cast (show 0 < ns j by omega)
  let D : ℝ := K/(gs j : ℝ)*(ns j : ℝ)^2
  have hD : 0 ≤ D := by dsimp only [D]; positivity
  have hm := probability_lintegral_upper H T MI hgj hnj L D hL hD
    (fun x hx => (div_le_iff₀ (sq_pos_of_pos hnR)).mp (hj x hx))
  obtain ⟨hc,hI⟩ := count_integrable_and_bound H T MI L (D*(L^2/2)^2) (by positivity) hm
  have hShell (X : G.Moduli (gs j) (ns j) (fun _ => 0)) :
      |weightedSum H T X L F| ≤ B * (count H T X L : ℝ) :=
    weightedSum_norm_bound H T X L F B hFbox
  have hi : Integrable (fun X : G.Moduli (gs j) (ns j) (fun _ => 0) => weightedSum H T X L F)
      (wpProbability G (gs j) (ns j)) := by
    apply Integrable.mono' (hc.const_mul B)
      (weightedSum_real_measurable H T MI L F hF).aestronglyMeasurable
    exact Eventually.of_forall fun X => by rw [Real.norm_eq_abs]; exact hShell X
  refine ⟨hi,?_⟩
  calc
    _ ≤ (∫ X : G.Moduli (gs j) (ns j) (fun _ => 0), B * (count H T X L : ℝ)
        ∂wpProbability G (gs j) (ns j)) /(ns j : ℝ)^2 :=
      div_le_div_of_nonneg_right (integral_mono hi.abs (hc.const_mul B) hShell) (sq_nonneg _)
    _ ≤ (B*(D*(L^2/2)^2))/(ns j : ℝ)^2 := by
      rw [integral_const_mul]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hI hB) (sq_nonneg _)
    _ = (B*K*(L^2/2)^2)/(gs j : ℝ) := by dsimp only [D]; field_simp [hnR.ne']
    _ ≤ C/(gs j : ℝ) := div_le_div_of_nonneg_right (by dsimp only [C]; linarith) (Nat.cast_nonneg _)

end WP.V5.Stage1.OtherDisjointPairs
