import Papers.WP.Proof.RandomGeometry.V5Dense.CrossoverNestedDeletion

/-! Delete the actual bad-cap flags on the same band sample as the
factorial moment. No independence or extra loss per selected cap. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
open Set MeasureTheory Filter
open scoped Classical BigOperators Topology ENNReal
universe u v w z

namespace WP.V5.DenseCapCount
open WP WP.External WP.RandomGeometry WP.V5.DenseGeometry WP.V5.DenseShifts

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} (T : MulticurveTopology.{u,v,w,z} G H)
  (MI : MirzakhaniIntegration G H T) {g n : ℕ}

/-- The physical candidates that fail the intrinsic cutoff screen. -/
def originalCrossoverFailedCaps (X : G.Moduli g n (fun _=>0))
    (bad : H.Primitive g n X → Prop) : Finset (H.Primitive g n X) :=
  (originalCrossoverCaps (H:=H) X).filter bad

/-- On the same surface, erase bad caps and both endpoints of every
other eligible nested pair. -/
def originalCrossoverGoodCaps (X : G.Moduli g n (fun _=>0))
    (bad : H.Primitive g n X → Prop) : Finset (H.Primitive g n X) :=
  originalCrossoverSurvivingCaps (H:=H) X \ originalCrossoverFailedCaps X bad

theorem original_good_cap_count_lower (X : G.Moduli g n (fun _=>0))
    (bad : H.Primitive g n X → Prop) :
    originalCrossoverCapCount H X ≤
      (originalCrossoverGoodCaps X bad).card +
        (originalCrossoverFailedCaps X bad).card +
        2*(originalCrossoverNestedPairs (H:=H) X).card := by
  have he : (originalCrossoverSurvivingCaps (H:=H) X).card ≤
      (originalCrossoverGoodCaps X bad).card + (originalCrossoverFailedCaps X bad).card :=
    Finset.card_le_card_sdiff_add_card
  exact (original_crossover_surviving_cap_count_lower X).trans (Nat.add_le_add_right he _)

theorem original_good_cap_mem (X : G.Moduli g n (fun _=>0))
    (bad : H.Primitive g n X → Prop) {q : H.Primitive g n X}
    (hq : q ∈ originalCrossoverGoodCaps X bad) :
    q ∈ originalCrossoverCaps (H:=H) X ∧ ¬bad q := by
  have h := Finset.mem_sdiff.mp hq
  have hCap := (Finset.mem_sdiff.mp h.1).1
  exact ⟨hCap,fun hj => h.2 (Finset.mem_filter.mpr ⟨hCap,hj⟩)⟩

include MI in
/-- After the genuine bad-cap mean has been shown to be (o(mu)),
this deletes bad candidates and nested endpoints simultaneously under
the original WP law. The retained set is a positive fraction of the
same mean and has pairwise disjoint cap interiors. -/
theorem original_crossover_good_caps_fraction (C : CollarGeometry G H T)
    (n : ℕ → ℕ) (hn : DenseGrowth n) (c : ℝ) (hc : 0 < c)
    (hCubic : Tendsto (fun g => (n g:ℝ)/(g:ℝ)^3) atTop (𝓝 c))
    (bad : ∀ g (X : G.Moduli g (n g) (fun _=>0)), H.Primitive g (n g) X → Prop)
    (hBad : ∀ g, Measurable (fun X => ((originalCrossoverFailedCaps X (bad g X)).card:ℝ)))
    (hMean : Tendsto (fun g =>
      (∫ X, ((originalCrossoverFailedCaps X (bad g X)).card:ℝ) ∂wpProbability G g (n g)) /
        (∫ X, (originalCrossoverCapCount H X:ℝ) ∂wpProbability G g (n g))) atTop (𝓝 0)) :
    let m g := ∫ X, (originalCrossoverCapCount H X:ℝ) ∂wpProbability G g (n g)
    ∃ E : ∀ g, Set (G.Moduli g (n g) (fun _=>0)),
      (∀ g, MeasurableSet (E g)) ∧
      Tendsto (fun g => (wpProbability G g (n g)).real (E g)) atTop (𝓝 1) ∧
      ∀ᶠ g in atTop, ∀ X ∈ E g,
        m g/4 ≤ ((originalCrossoverGoodCaps X (bad g X)).card:ℝ) ∧
        ∀ q : H.Primitive g (n g) X × H.Primitive g (n g) X,
          q.1 ∈ originalCrossoverGoodCaps X (bad g X) →
          q.2 ∈ originalCrossoverGoodCaps X (bad g X) →
          q.1 ≠ q.2 → q ∈ originalCrossoverDisjointPairs (H:=H) X := by
  classical
  let M g := G.Moduli g (n g) (fun _=>0)
  let m g := ∫ X : M g, (originalCrossoverCapCount H X:ℝ) ∂wpProbability G g (n g)
  let Z (g : ℕ) (X : M g) := (originalCrossoverCapCount H X:ℝ)
  let N (g : ℕ) (X : M g) := ((originalCrossoverNestedPairs (H:=H) X).card:ℝ)
  let B (g : ℕ) (X : M g) := ((originalCrossoverFailedCaps X (bad g X)).card:ℝ)
  let Q₀ (g : ℕ) : Set (M g) := {X | (1/4:ℝ) ≤ |Z g X/m g-1|}
  let Q₁ (g : ℕ) : Set (M g) := {X | (1/8:ℝ)*m g ≤ N g X}
  let Q₂ (g : ℕ) : Set (M g) := {X | (1/8:ℝ)*m g ≤ B g X}
  let short := fun g : ℕ => 1 ≤ g ∧ crossoverCapLength g < 2*Real.arsinh 1
  let Q (g : ℕ) : Set (M g) := if short g then Q₀ g ∪ Q₁ g ∪ Q₂ g else univ
  have hShort : ∀ᶠ g in atTop, short g :=
    (eventually_ge_atTop (1:ℕ)).and (crossover_cap_length_tendsto_zero.eventually_lt_const
      (mul_pos (by norm_num) (Real.arsinh_pos_iff.mpr one_pos)))
  have hm : Tendsto m atTop atTop :=
    original_crossover_cap_count_mean_tendsto_atTop H T MI n hn c hc hCubic
  have hQ₀ : Tendsto (fun g => (wpProbability G g (n g)).real (Q₀ g)) atTop (𝓝 0) :=
    original_crossover_cap_count_concentration T MI C n hn c hc hCubic (1/4) (by norm_num)
  have hQ₁ : Tendsto (fun g => (wpProbability G g (n g)).real (Q₁ g)) atTop (𝓝 0) :=
    original_crossover_nested_pair_count_small_in_probability T MI C n hn c hc hCubic (1/8) (by norm_num)
  have hQ₂ : Tendsto (fun g => (wpProbability G g (n g)).real (Q₂ g)) atTop (𝓝 0) := by
    have ht := hMean.div_const (1/8:ℝ)
    rw [zero_div] at ht
    refine squeeze_zero' (Eventually.of_forall (fun _ => measureReal_nonneg)) ?_ ht
    filter_upwards [hShort,hm.eventually_gt_atTop 0,
      WP.Spectral.wpProbability_eventually_probability P G n
        ((dense_cusps_tendsto n hn).eventually_ge_atTop 1)] with g hg hμ hProb
    let : IsProbabilityMeasure (wpProbability G g (n g)) := hProb
    have hZ : Integrable (Z g) (wpProbability G g (n g)) :=
      (original_crossover_cap_count_memLp T C hg.2 (g:=g) (n:=n g) 1).integrable le_rfl
    have hb : Integrable (B g) (wpProbability G g (n g)) := by
      apply hZ.mono' (hBad g).aestronglyMeasurable
      filter_upwards [] with X
      rw [Real.norm_eq_abs,abs_of_nonneg (Nat.cast_nonneg _)]
      change ((originalCrossoverFailedCaps X (bad g X)).card:ℝ) ≤ (originalCrossoverCapCount H X:ℝ)
      rw [←original_crossover_caps_card]
      exact_mod_cast (Finset.card_filter_le _ _)
    have hMarkov := mul_meas_ge_le_integral_of_nonneg (μ:=wpProbability G g (n g)) (f:=B g)
      (ae_of_all _ (fun _ => Nat.cast_nonneg _)) hb ((1/8:ℝ)*m g)
    apply (le_div_iff₀ (by norm_num : (0:ℝ)<1/8)).mpr
    apply (le_div_iff₀ hμ).mpr
    simpa only [Q₂,mul_assoc,mul_comm,mul_left_comm] using hMarkov
  have hMeas (g : ℕ) : MeasurableSet (Q g) := by
    unfold Q
    split_ifs with h
    · refine ((measurableSet_le measurable_const
        (((original_crossover_cap_count_measurable (H:=H)).div_const _).sub measurable_const).abs).union
        (measurableSet_le measurable_const
          (original_crossover_nested_pair_count_measurable T MI C h.1 h.2))).union
        (measurableSet_le measurable_const (hBad g))
    · exact MeasurableSet.univ
  have hQ : Tendsto (fun g => (wpProbability G g (n g)).real (Q g)) atTop (𝓝 0) := by
    have ht := (hQ₀.add hQ₁).add hQ₂
    simp only [zero_add] at ht
    refine squeeze_zero' (Eventually.of_forall (fun _ => measureReal_nonneg)) ?_ ht
    filter_upwards [hShort] with g hg
    rw [show Q g = Q₀ g ∪ Q₁ g ∪ Q₂ g by simp [Q,hg]]
    exact (measureReal_union_le _ _).trans (add_le_add (measureReal_union_le _ _) le_rfl)
  refine ⟨fun g => (Q g)ᶜ, (fun g => (hMeas g).compl), ?_,?_⟩
  · have ht : Tendsto (fun g => 1 - (wpProbability G g (n g)).real (Q g)) atTop (𝓝 1) := by
      simpa only [sub_zero] using tendsto_const_nhds.sub hQ
    apply ht.congr'
    filter_upwards [WP.Spectral.wpProbability_eventually_probability P G n
      ((dense_cusps_tendsto n hn).eventually_ge_atTop 1)] with g hp
    let : IsProbabilityMeasure (wpProbability G g (n g)) := hp
    exact (probReal_compl_eq_one_sub (hMeas g)).symm
  · filter_upwards [hShort,hm.eventually_gt_atTop 0] with g hg hμ
    intro X hX
    have h' : X ∉ Q₀ g ∪ Q₁ g ∪ Q₂ g := by
      simpa [Q,hg] using hX
    have hZ : (3/4:ℝ)*m g < Z g X := by
      apply (lt_div_iff₀ hμ).mp
      have h := (abs_lt.mp (lt_of_not_ge (fun h => h' (.inl (.inl h))) :
          |Z g X/m g-1| < (1/4:ℝ))).1
      linarith
    have hN : N g X < (1/8:ℝ)*m g := lt_of_not_ge (fun h => h' (.inl (.inr h)))
    have hB : B g X < (1/8:ℝ)*m g := lt_of_not_ge (fun h => h' (.inr h))
    have hKeep : Z g X ≤ ((originalCrossoverGoodCaps X (bad g X)).card:ℝ) + B g X + 2*N g X := by
      dsimp only [Z,B,N]
      exact_mod_cast original_good_cap_count_lower X (bad g X)
    refine ⟨by linarith only [hB,hN,hZ,hKeep,hμ],?_⟩
    intro q hq₁ hq₂ hq
    exact original_crossover_surviving_caps_disjoint T C hg.1 X hg.2
      (Finset.mem_sdiff.mp hq₁).1 (Finset.mem_sdiff.mp hq₂).1 hq

end WP.V5.DenseCapCount
