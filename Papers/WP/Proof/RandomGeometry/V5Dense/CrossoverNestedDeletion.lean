import Papers.WP.Proof.RandomGeometry.V5Dense.CrossoverSecondMoment

/-! Deleting the two endpoints of each nested pair on the original WP
surface leaves a growing family of disjoint caps at the cubic crossover. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open Set Filter MeasureTheory
open scoped Classical Topology ENNReal BigOperators
universe u v w z

namespace WP.V5.DenseCapCount
open WP WP.External WP.RandomGeometry WP.V5.DenseGeometry WP.V5.DenseShifts

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} (T : MulticurveTopology.{u,v,w,z} G H)
  (MI : MirzakhaniIntegration G H T) {g n : ℕ}

/-- Remove both endpoints of every original strict nested pair, keeping the
same cap candidates and the same waist-length and cusp-number cutoffs. -/
def originalCrossoverSurvivingCaps (X : G.Moduli g n (fun _ => 0)) :
    Finset (H.Primitive g n X) :=
  originalCrossoverCaps (H:=H) X \
    ((originalCrossoverNestedPairs (H:=H) X).image Prod.fst ∪
      (originalCrossoverNestedPairs (H:=H) X).image Prod.snd)

theorem original_crossover_surviving_cap_count_lower (X : G.Moduli g n (fun _ => 0)) :
    originalCrossoverCapCount H X ≤ (originalCrossoverSurvivingCaps (H:=H) X).card +
      2 * (originalCrossoverNestedPairs (H:=H) X).card := by
  classical
  let N := originalCrossoverNestedPairs (H:=H) X
  rw [← original_crossover_caps_card (H:=H)]
  calc
    _ ≤ (originalCrossoverSurvivingCaps (H:=H) X).card +
        (N.image Prod.fst ∪ N.image Prod.snd).card := Finset.card_le_card_sdiff_add_card
    _ ≤ _ := by
      have hc := (Finset.card_union_le (N.image Prod.fst) (N.image Prod.snd)).trans
        (add_le_add Finset.card_image_le Finset.card_image_le)
      apply Nat.add_le_add_left
      simpa only [N,two_mul] using hc

/-- Every retained pair is in the actual disjoint star sector. -/
theorem original_crossover_surviving_caps_disjoint (C : CollarGeometry G H T)
    (hg : 1 ≤ g) (X : G.Moduli g n (fun _ => 0))
    (hL : crossoverCapLength g < 2 * Real.arsinh 1)
    {q : H.Primitive g n X × H.Primitive g n X}
    (h₀ : q.1 ∈ originalCrossoverSurvivingCaps (H:=H) X)
    (h₁ : q.2 ∈ originalCrossoverSurvivingCaps (H:=H) X) (hne : q.1 ≠ q.2) :
    q ∈ originalCrossoverDisjointPairs (H:=H) X := by
  classical
  obtain ⟨hm₀,hn₀⟩ := Finset.mem_sdiff.mp h₀
  obtain ⟨hm₁,_⟩ := Finset.mem_sdiff.mp h₁
  rcases original_crossover_pair_mem_disjoint_or_nested T C hg X hL q
    (Finset.mem_offDiag.mpr ⟨hm₀,hm₁,hne⟩) with hd | hn | hn
  · exact hd
  · exact (hn₀ (Finset.mem_union_left _ (Finset.mem_image_of_mem Prod.fst hn))).elim
  · exact (hn₀ (Finset.mem_union_right _ (Finset.mem_image_of_mem Prod.snd hn))).elim

include MI in
/-- The physical nested count is measurable. This follows from the genuine
factorial partition and the measurable star sum on the same actual sample. -/
theorem original_crossover_nested_pair_count_measurable (C : CollarGeometry G H T)
    (hg : 1 ≤ g) (hL : crossoverCapLength g < 2 * Real.arsinh 1) :
    Measurable (fun X : G.Moduli g n (fun _ => 0) =>
      ((originalCrossoverNestedPairs (H:=H) X).card : ℝ)) := by
  classical
  let D (X : G.Moduli g n (fun _ => 0)) := ∑ j : Fin 2 → ↥(crossoverCapBand g),
    generalPlanarStarWindowSum T g n 2 (fun i => (j i).val+2)
      (pantsWindowTest (fun _ => Ioc 0 (crossoverCapLength g))) X
  let F (X : G.Moduli g n (fun _ => 0)) :=
    ((originalCrossoverCapCount H X * (originalCrossoverCapCount H X - 1) : ℕ) : ℝ)
  have hD : Measurable D := by
    exact Finset.measurable_sum _ (fun j _ => generalPlanarStarWindowSum_measurable H T MI
      _ _ (fun _ => measurableSet_Ioc))
  have hZ : Measurable (originalCrossoverCapCount H (g:=g) (n:=n)) := by
    exact Finset.measurable_sum _ (fun j _ => H.measurable_planarCount g n
      (j+2) (crossoverCapLength g))
  have hF : Measurable F :=
    (measurable_of_countable (fun k : ℕ => ((k * (k-1) : ℕ) : ℝ))).comp hZ
  have hEq (X : G.Moduli g n (fun _ => 0)) :
      ((originalCrossoverNestedPairs (H:=H) X).card : ℝ) = (F X - (D X).toReal) / 2 := by
    have h := congrArg (fun k : ℕ => (k : ℝ)) (original_crossover_pair_card_partition T C hg X hL)
    have hD' : ((originalCrossoverDisjointPairs (H:=H) X).card : ℝ) = (D X).toReal := by
      simpa only [ENNReal.toReal_natCast] using congrArg ENNReal.toReal
        (original_crossover_disjoint_pairs_card_eq_star_sum T C hg X hL)
    change F X = _ at h
    simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,hD'] at h
    linarith only [h]
  rw [funext hEq]
  exact (hF.sub hD.ennreal_toReal).div_const 2

include MI in
theorem original_crossover_nested_pair_count_integrable (C : CollarGeometry G H T)
    (hg : 1 ≤ g) (hL : crossoverCapLength g < 2 * Real.arsinh 1) :
    Integrable (fun X : G.Moduli g n (fun _ => 0) =>
      ((originalCrossoverNestedPairs (H:=H) X).card : ℝ)) (wpProbability G g n) := by
  refine (original_crossover_cap_count_memLp T C hL (g:=g) (n:=n) 2).integrable_sq.mono'
    (original_crossover_nested_pair_count_measurable T MI C hg hL).aestronglyMeasurable ?_
  filter_upwards [] with X
  rw [Real.norm_eq_abs,abs_of_nonneg (Nat.cast_nonneg _)]
  have hN : (originalCrossoverNestedPairs (H:=H) X).card ≤ (originalCrossoverCapCount H X)^2 := by
    rw [← original_crossover_caps_card (H:=H),pow_two,← Finset.card_product]
    exact Finset.card_le_card (Finset.filter_subset _ _)
  exact_mod_cast hN

include MI in
/-- Any fixed positive fraction of the mean total count dominates the
nested pairs with probability tending to one. -/
theorem original_crossover_nested_pair_count_small_in_probability
    (C : CollarGeometry G H T) (n : ℕ → ℕ) (hn : DenseGrowth n)
    (c : ℝ) (hc : 0 < c) (hCubic : Tendsto (fun g => (n g:ℝ)/(g:ℝ)^3) atTop (𝓝 c))
    (ε : ℝ) (hε : 0 < ε) :
    let m g := ∫ X : G.Moduli g (n g) (fun _ => 0), (originalCrossoverCapCount H X : ℝ)
      ∂wpProbability G g (n g)
    Tendsto (fun g => (wpProbability G g (n g)).real
      {X | ε * m g ≤ ((originalCrossoverNestedPairs (H:=H) X).card : ℝ)}) atTop (𝓝 0) := by
  intro m
  have hN := original_crossover_nested_pairs_mean_normalized_zero T MI C n hn c hc hCubic
  have hTop := hN.div_const ε
  rw [zero_div] at hTop
  apply squeeze_zero' (Eventually.of_forall (fun _ => measureReal_nonneg)) ?_ hTop
  have hm : Tendsto m atTop atTop := original_crossover_cap_count_mean_tendsto_atTop H T MI n hn c hc hCubic
  have hδ : 0 < 2*Real.arsinh 1 := mul_pos (by norm_num) (Real.arsinh_pos_iff.mpr one_pos)
  filter_upwards [hm.eventually_gt_atTop 0,eventually_ge_atTop (1:ℕ),
    crossover_cap_length_tendsto_zero.eventually_lt_const hδ] with g hpos hg hL
  let N (X : G.Moduli g (n g) (fun _ => 0)) := ((originalCrossoverNestedPairs (H:=H) X).card : ℝ)
  have hi : Integrable N (wpProbability G g (n g)) :=
    original_crossover_nested_pair_count_integrable T MI C hg hL
  have hI : (∫ X, N X ∂wpProbability G g (n g)) =
      (∫⁻ X : G.Moduli g (n g) (fun _ => 0), ((originalCrossoverNestedPairs (H:=H) X).card : ℝ≥0∞)
        ∂wpProbability G g (n g)).toReal := by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ (fun X => show 0 ≤ N X from Nat.cast_nonneg _))
      hi.aestronglyMeasurable]
    simp [N]
  have hM := mul_meas_ge_le_integral_of_nonneg (μ:=wpProbability G g (n g)) (f:=N)
    (ae_of_all _ (fun X => show 0 ≤ N X from Nat.cast_nonneg _)) hi (ε * m g)
  rw [hI] at hM
  apply (le_div_iff₀ hε).mpr
  apply (le_div_iff₀ hpos).mpr
  simpa only [N, mul_assoc, mul_comm, mul_left_comm] using hM


include MI in
/-- With WP probability tending to one, for each fixed order there are
enough actual band caps even after deletion of all nested endpoints.
The same measurable events work for every fixed order. -/
theorem original_crossover_disjoint_caps_abundant (C : CollarGeometry G H T)
    (n : ℕ → ℕ) (hn : DenseGrowth n) (c : ℝ) (hc : 0 < c)
    (hCubic : Tendsto (fun g => (n g:ℝ)/(g:ℝ)^3) atTop (𝓝 c)) :
    ∃ E : ∀ g, Set (G.Moduli g (n g) (fun _ => 0)),
      (∀ g, MeasurableSet (E g)) ∧
      Tendsto (fun g => (wpProbability G g (n g)).real (E g)) atTop (𝓝 1) ∧
      ∀ r : ℕ, ∀ᶠ g in atTop, ∀ X ∈ E g,
        r ≤ (originalCrossoverSurvivingCaps (H:=H) X).card ∧
        ∀ q : H.Primitive g (n g) X × H.Primitive g (n g) X,
          q.1 ∈ originalCrossoverSurvivingCaps (H:=H) X →
          q.2 ∈ originalCrossoverSurvivingCaps (H:=H) X →
          q.1 ≠ q.2 → q ∈ originalCrossoverDisjointPairs (H:=H) X := by
  classical
  let M g := G.Moduli g (n g) (fun _ => 0)
  let m g := ∫ X : M g, (originalCrossoverCapCount H X : ℝ) ∂wpProbability G g (n g)
  let B₀ (g : ℕ) : Set (M g) := {X | (1/4:ℝ) ≤ |(originalCrossoverCapCount H X : ℝ) / m g - 1|}
  let B₁ (g : ℕ) : Set (M g) := {X | (1/8:ℝ) * m g ≤ ((originalCrossoverNestedPairs (H:=H) X).card : ℝ)}
  let Bad (g : ℕ) : Set (M g) :=
    if 1 ≤ g ∧ crossoverCapLength g < 2 * Real.arsinh 1 then B₀ g ∪ B₁ g else univ
  have hMeas (g : ℕ) : MeasurableSet (Bad g) := by
    unfold Bad
    split_ifs with hs
    · apply MeasurableSet.union
      · exact measurableSet_le measurable_const
          (((original_crossover_cap_count_measurable (H:=H)).div_const _).sub measurable_const).abs
      · exact measurableSet_le measurable_const (original_crossover_nested_pair_count_measurable
          T MI C hs.1 hs.2)
    · exact MeasurableSet.univ
  have hδ : 0 < 2 * Real.arsinh 1 := mul_pos (by norm_num) (Real.arsinh_pos_iff.mpr one_pos)
  have hShort : ∀ᶠ g in atTop, 1 ≤ g ∧ crossoverCapLength g < 2 * Real.arsinh 1 :=
    (eventually_ge_atTop (1:ℕ)).and (crossover_cap_length_tendsto_zero.eventually_lt_const hδ)
  have h₀ : Tendsto (fun g => (wpProbability G g (n g)).real (B₀ g)) atTop (𝓝 0) :=
    original_crossover_cap_count_concentration T MI C n hn c hc hCubic (1/4) (by norm_num)
  have h₁ : Tendsto (fun g => (wpProbability G g (n g)).real (B₁ g)) atTop (𝓝 0) :=
    original_crossover_nested_pair_count_small_in_probability T MI C n hn c hc hCubic (1/8) (by norm_num)
  have hBad : Tendsto (fun g => (wpProbability G g (n g)).real (Bad g)) atTop (𝓝 0) := by
    have ht := h₀.add h₁
    rw [zero_add] at ht
    apply squeeze_zero' (Eventually.of_forall fun g => measureReal_nonneg) ?_ ht
    filter_upwards [hShort] with g hg
    change (wpProbability G g (n g)).real (if _ then B₀ g ∪ B₁ g else univ) ≤ _
    rw [ite_eq_left hg]
    exact measureReal_union_le _ _
  refine ⟨fun g => (Bad g)ᶜ, (fun g => (hMeas g).compl), ?_, ?_⟩
  · have ht : Tendsto (fun g => 1 - (wpProbability G g (n g)).real (Bad g)) atTop (𝓝 1) := by
      simpa only [sub_zero] using tendsto_const_nhds.sub hBad
    apply ht.congr'
    filter_upwards [WP.Spectral.wpProbability_eventually_probability P G n
      ((dense_cusps_tendsto n hn).eventually_ge_atTop 1)] with g hp
    let : IsProbabilityMeasure (wpProbability G g (n g)) := hp
    exact (probReal_compl_eq_one_sub (hMeas g)).symm
  · intro r
    have hm : Tendsto m atTop atTop :=
      original_crossover_cap_count_mean_tendsto_atTop H T MI n hn c hc hCubic
    filter_upwards [hShort,hm.eventually_gt_atTop (2*(r:ℝ))] with g hg hm
    intro X hX
    change X ∉ (if _ then B₀ g ∪ B₁ g else univ) at hX
    rw [ite_eq_left hg] at hX
    have h0 : |(originalCrossoverCapCount H X : ℝ) / m g - 1| < 1/4 :=
      lt_of_not_ge (fun h => hX (.inl h))
    have h1 : ((originalCrossoverNestedPairs (H:=H) X).card : ℝ) < (1/8:ℝ)*m g :=
      lt_of_not_ge (fun h => hX (.inr h))
    have hμ : 0 < m g := (show 0 ≤ 2*(r:ℝ) by positivity).trans_lt hm
    have hZDiv : (3/4:ℝ) < (originalCrossoverCapCount H X : ℝ) / m g := by
      have h := (abs_lt.mp h0).1
      linarith only [h]
    have hZ := (lt_div_iff₀ hμ).mp hZDiv
    have hPart : (originalCrossoverCapCount H X : ℝ) ≤
        ((originalCrossoverSurvivingCaps (H:=H) X).card : ℝ) +
          2*((originalCrossoverNestedPairs (H:=H) X).card : ℝ) := by
      exact_mod_cast original_crossover_surviving_cap_count_lower X
    refine ⟨?_,fun q hq₀ hq₁ hne => original_crossover_surviving_caps_disjoint
      T C hg.1 X hg.2 hq₀ hq₁ hne⟩
    exact_mod_cast (show (r:ℝ) ≤ ((originalCrossoverSurvivingCaps (H:=H) X).card : ℝ) by
      linarith only [hZ,h1,hPart,hm])

end WP.V5.DenseCapCount
