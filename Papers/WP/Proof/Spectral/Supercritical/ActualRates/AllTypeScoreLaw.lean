import Papers.WP.Proof.Spectral.Supercritical.ActualRates.AllTypeScoreProcess
import Papers.WP.Proof.Spectral.Supercritical.ActualRates.TypedTail
import Papers.WP.Proof.Geometry.PlanarFirstMoment.Finiteness
import Papers.WP.Proof.Probability.PoissonTruncation
import Papers.WP.Proof.RandomGeometry.PantsRationalWindows

/-! Removing the finite-type truncation in the physical score law. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
universe u v w z

namespace WP.V5.Stage1.SupercriticalPlanarScore
open WP WP.External WP.Probability WP.RandomGeometry WP.V5.DenseGeometry
open Filter Set MeasureTheory
open scoped ENNReal NNReal BigOperators _root_.Topology

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  (H : HyperbolicCurveGeometry.{u,v,w} G) (T : MulticurveTopology.{u,v,w,z} G H)
  (C : CollarGeometry G H T) (MI : MirzakhaniIntegration G H T)

def largeTypeScoreCount {g n : ℕ} (X : G.Moduli g n (fun _ => 0))
    (K : ℕ) (t : ℝ) : ℕ :=
  ∑ k ∈ Finset.Icc (K+2) n, H.planarCount X k (scoreWaistRadius g n k t)

def scoreBadEvent (n : ℕ → ℕ) (t : ℝ) (K g : ℕ) :
    Set (G.Moduli g (n g) (fun _ => 0)) :=
  {X | 0 < largeTypeScoreCount H X K t}

private theorem measurable_large_type_count {g n : ℕ} (K : ℕ) (t : ℝ) :
    Measurable (fun X : G.Moduli g n (fun _ => 0) => largeTypeScoreCount H X K t) :=
  Finset.measurable_sum _ (fun k _ => H.measurable_planarCount g n k _)

include T MI in
theorem scoreBadEvent_small (n : ℕ → ℕ)
    (hn : Tendsto (fun g : ℕ => (n g : ℝ)/Real.sqrt g) atTop atTop)
    (M : ℝ) (hM : 0 < M) (hDensity : ∀ᶠ g in atTop, (n g : ℝ) ≤ M*g)
    (t : ℝ) (ht : 0 ≤ t) :
    ∀ ε > (0:ℝ), ∃ K₀ : ℕ, ∀ K ≥ K₀, ∀ᶠ g in atTop,
      (wpProbability G g (n g)).real (scoreBadEvent H n t K g) ≤ ε := by
  intro ε hε
  obtain ⟨J,_,hJ⟩ := actual_bounded_density_score_large_type_tail H T MI n hn M hM hDensity t ht ε hε
  refine ⟨J,fun K hK => ?_⟩
  filter_upwards [hJ,eventually_ge_atTop (2 : ℕ)] with g hg hg₂
  let N := fun X : G.Moduli g (n g) (fun _ => 0) => largeTypeScoreCount H X K t
  have hN : Measurable N := measurable_large_type_count H K t
  have hintegrable (k : ℕ) :
      Integrable (fun X : G.Moduli g (n g) (fun _ => 0) =>
        (H.planarCount X k (scoreWaistRadius g (n g) k t):ℝ)) (wpProbability G g (n g)) :=
    WP.V5.Stage1.SinglePlanar.single_planar_integrable G T MI hg₂ k _
  have hi : Integrable (fun X => (N X : ℝ)) (wpProbability G g (n g)) := by
    simpa only [N,largeTypeScoreCount,Nat.cast_sum] using
      (integrable_finsetSum _ (fun k _ => hintegrable k))
  have hn₀ : ∀ᵐ X ∂wpProbability G g (n g), (0 : ℝ) ≤ N X :=
    Eventually.of_forall (fun _ => Nat.cast_nonneg _)
  have hsub : Finset.Icc (K+2) (n g) ⊆ Finset.Icc (J+1) (n g) := by
    intro k hk
    obtain ⟨ha,hb⟩ := Finset.mem_Icc.mp hk
    exact Finset.mem_Icc.mpr ⟨by omega,hb⟩
  have hmean : (∫ X, (N X : ℝ) ∂wpProbability G g (n g)) ≤ ε := by
    simp only [N,largeTypeScoreCount,Nat.cast_sum]
    rw [integral_finsetSum _ (fun k _ => hintegrable k)]
    exact (Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun k _ _ => integral_nonneg (fun _ => Nat.cast_nonneg _))).trans hg
  have hcast : Measurable (fun X => (N X : ℝ≥0∞)) := Measurable.of_discrete.comp hN
  have hmark := meas_ge_le_lintegral_div (μ := wpProbability G g (n g)) hcast.aemeasurable
    (by norm_num : (1 : ℝ≥0∞) ≠ 0) (by norm_num : (1 : ℝ≥0∞) ≠ ⊤)
  have hset : {X | (1 : ℝ≥0∞) ≤ N X} = scoreBadEvent H n t K g := by
    ext X
    change (1 : ℝ≥0∞) ≤ (N X : ℝ≥0∞) ↔ 0 < N X
    exact_mod_cast (Nat.one_le_iff_ne_zero.trans Nat.pos_iff_ne_zero.symm)
  rw [div_one,hset] at hmark
  have hle : wpProbability G g (n g) (scoreBadEvent H n t K g) ≤ ENNReal.ofReal ε := by
    apply hmark.trans
    simp_rw [←ENNReal.ofReal_natCast]
    rw [←ofReal_integral_eq_lintegral_ofReal hi hn₀]
    exact ENNReal.ofReal_le_ofReal hmean
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans_eq (ENNReal.toReal_ofReal hε.le)

private theorem score_scale_comparison (n : ℕ → ℕ)
    (hn : Tendsto (fun g : ℕ => (n g : ℝ)/Real.sqrt g) atTop atTop) :
    ∀ᶠ g in atTop, 0 < Real.sqrt (primitivePlanarEffectiveScale g (n g)) ∧
      Real.sqrt (primitivePlanarEffectiveScale g (n g)) ≤ 2 * pantsLengthScale g (n g) := by
  have hr := primitive_planar_scale_ratio_tendsto_one n (WP.Spectral.fast_cusps_eventually_two n hn)
  filter_upwards [hr.eventually (eventually_lt_nhds (show (1:ℝ) < 4 by norm_num)),
    pantsLengthScale_eventually_eq_sqrt n hn, (WP.Spectral.pantsScale_tendsto_atTop n hn).eventually_gt_atTop 0,
    (primitive_planar_scale_tendsto_atTop n hn).eventually_gt_atTop 0] with g hratio hs hp hQ
  refine ⟨Real.sqrt_pos.mpr hQ,?_⟩
  rw [hs]
  calc
    _ ≤ Real.sqrt (4 * pantsScale g (n g)) := Real.sqrt_le_sqrt ((div_lt_iff₀ hp).mp hratio).le
    _ = _ := by rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 4),show Real.sqrt 4 = 2 by norm_num]

private theorem planarCount_mono {g n : ℕ} (X : G.Moduli g n (fun _ => 0)) (k : ℕ)
    {a b : ℝ} (hab : a ≤ b) : H.planarCount X k a ≤ H.planarCount X k b := by
  rw [H.planarCount_eq_card,H.planarCount_eq_card]
  apply Finset.card_le_card
  intro γ hγ
  obtain ⟨hL,hside⟩ := (H.mem_shortPlanar X k a γ).mp hγ
  exact (H.mem_shortPlanar X k b γ).mpr ⟨hL.trans hab,hside⟩

private theorem prefix_eq_off_large_type {g n : ℕ} (X : G.Moduli g n (fun _ => 0))
    (s : PositiveScale) (K : ℕ) (hK : K ≤ n-1) (t W : ℝ≥0) (ht : t ≤ W)
    (hQ : 0 < Real.sqrt (primitivePlanarEffectiveScale g n))
    (hscale : Real.sqrt (primitivePlanarEffectiveScale g n) ≤ 2 * pantsLengthScale g n)
    (hX : ¬ 0 < largeTypeScoreCount H X K (2*(W:ℝ)/(s.val:ℝ))) :
    (allTypeScorePoint H X s).count ℝ≥0 (nnrealPrefixWindow t) =
      (finiteTypeScorePoint H X s K).count ℝ≥0 (nnrealPrefixWindow t) := by
  rw [allTypeScorePoint,finiteTypeScorePoint_prefix,finiteTypeScorePoint_prefix]
  symm
  apply Finset.sum_subset (Finset.range_mono hK)
  intro j hj hnj
  have hjK : K ≤ j := by simpa only [Finset.mem_range,not_lt] using hnj
  have hjn := Finset.mem_range.mp hj
  have hk : j+2 ∈ Finset.Icc (K+2) n := Finset.mem_Icc.mpr ⟨by omega,by omega⟩
  have hz : H.planarCount X (j+2) (scoreWaistRadius g n (j+2) (2*(W:ℝ)/(s.val:ℝ))) = 0 := by
    apply Nat.eq_zero_of_le_zero
    have hh := Finset.single_le_sum (f := fun k => H.planarCount X k
      (scoreWaistRadius g n k (2*(W:ℝ)/(s.val:ℝ)))) (fun _ _ => Nat.zero_le _) hk
    exact hh.trans (Nat.le_of_not_gt hX)
  apply Nat.eq_zero_of_le_zero
  rw [←hz]
  apply planarCount_mono H X
  unfold scoreWaistRadius
  have hs : 0 < (s.val:ℝ) := by exact_mod_cast s.property
  have hq := pantsLengthScale_pos g n
  have ht' : (t:ℝ) ≤ W := by exact_mod_cast ht
  push_cast
  rw [show (j:ℝ)+2-1=(j:ℝ)+1 by ring]
  rw [div_le_div_iff₀ hq hQ]
  calc
    (t:ℝ)*((j:ℝ)+1)/(s.val:ℝ)*Real.sqrt (primitivePlanarEffectiveScale g n)
        ≤ (W:ℝ)*((j:ℝ)+1)/(s.val:ℝ)*(2*pantsLengthScale g n) := by gcongr
    _ = 2*(W:ℝ)/(s.val:ℝ)*((j:ℝ)+1)*pantsLengthScale g n := by ring

include C T MI in
/-- The actual all-type physical score counts have the quadratic Poisson
law on every finite pairwise disjoint family of bounded score windows. -/
theorem original_all_type_score_Ioc_counts_poisson (n : ℕ → ℕ)
    (hn : Tendsto (fun g : ℕ => (n g : ℝ)/Real.sqrt g) atTop atTop)
    (M : ℝ) (hM : 0 < M) (hDensity : ∀ᶠ g in atTop, (n g : ℝ) ≤ M*g)
    (l : ℝ≥0∞) (hlf : l ≠ ∞)
    (hl : Tendsto (fun g : ℕ => ENNReal.ofReal ((n g : ℝ)/g)) atTop (𝓝 l))
    (s : PositiveScale) (hNorm : (s.val : ℝ)^2 = areaMoment P 2 (planarDensitySaddle l))
    {d : ℕ} (lo hi : Fin d → ℝ≥0) (hab : ∀ j, lo j ≤ hi j)
    (hdis : Pairwise (fun j m => Disjoint (Ioc (lo j) (hi j)) (Ioc (lo m) (hi m)))) :
    LawConverges (fun g => wpProbability G g (n g))
      (fun _g X j => (allTypeScorePoint H X s).count ℝ≥0 (lengthIocWindow (lo j) (hi j)))
      (productPoissonMeasure (fun j => Real.toNNReal ((hi j : ℝ)^2-(lo j : ℝ)^2))) id := by
  let W : ℝ≥0 := Finset.univ.sup hi
  let t : ℝ := 2*(W:ℝ)/(s.val:ℝ)
  let μ := fun g => wpProbability G g (n g)
  let Y (K g : ℕ) (X : G.Moduli g (n g) (fun _ => 0)) j :=
    (finiteTypeScorePoint H X s K).count ℝ≥0 (lengthIocWindow (lo j) (hi j))
  have hmeas (g K : ℕ) : AEMeasurable (Y K g) (μ g) :=
    (Measurable.of_eval (fun j => pointMeasure_vague_count_measurable
      (lengthIocWindow (lo j) (hi j)))).comp_aemeasurable (finiteTypeScorePoint_aemeasurable H s K (μ g))
  apply lawConverges_poisson_of_truncations μ _ Y
    (fun K j => truncatedScoreRate P l K s.val (lo j) (hi j)) _
    (WP.Spectral.wpProbability_eventually_probability P G n
      ((pants_fast_cusps_tendsto_atTop n hn).eventually_ge_atTop 1))
    (Eventually.of_forall (fun g => hmeas g (n g-1)))
    (fun K => Eventually.of_forall (fun g => hmeas g K)) (scoreBadEvent H n t)
  · exact fun K => Eventually.of_forall (fun g => measurableSet_lt measurable_const (measurable_large_type_count H K t))
  · intro K
    filter_upwards [score_scale_comparison n hn,
      (pants_fast_cusps_tendsto_atTop n hn).eventually_ge_atTop (K+1)] with g hg hnK
    intro X hX
    funext j
    have hw : hi j ≤ W := Finset.le_sup (Finset.mem_univ j)
    change (allTypeScorePoint H X s).count ℝ≥0 (nnrealIocWindow (lo j) (hi j)) =
      (finiteTypeScorePoint H X s K).count ℝ≥0 (nnrealIocWindow (lo j) (hi j))
    rw [PointMeasure.count_nnrealIoc,PointMeasure.count_nnrealIoc,
      prefix_eq_off_large_type H X s K (by omega) _ W hw hg.1 hg.2 hX,
      prefix_eq_off_large_type H X s K (by omega) _ W ((hab j).trans hw) hg.1 hg.2 hX]
  · exact scoreBadEvent_small H T MI n hn M hM hDensity t (by dsimp [t]; positivity)
  · intro K
    have hY : Y K = fun g => truncatedScoreCounts H (g := g) (n := n g) K s.val lo hi := by
      funext g X
      exact finiteTypeScorePoint_count_vector H X s K lo hi
    rw [hY]
    exact original_finite_type_score_counts_poisson H T C MI K s.val s.property n hn lo hi hab hdis l hl
  · exact fun j => original_finite_type_score_rates_tendsto P l hlf s.val (lo j) (hi j) s.property hNorm (hab j)

include T C MI in
/-- On a convergent bounded-density sequence, the original physical score
process with the corresponding limit multiplier has the genuine vague law. -/
theorem original_all_type_score_poisson_fixed (n : ℕ → ℕ)
    (hn : Tendsto (fun g : ℕ => (n g : ℝ)/Real.sqrt g) atTop atTop)
    (M : ℝ) (hM : 0 < M) (hDensity : ∀ᶠ g in atTop, (n g : ℝ) ≤ M*g)
    (l : ℝ≥0∞) (hlf : l ≠ ∞)
    (hl : Tendsto (fun g : ℕ => ENNReal.ofReal ((n g : ℝ)/g)) atTop (𝓝 l))
    (s : PositiveScale) (hNorm : (s.val : ℝ)^2 = areaMoment P 2 (planarDensitySaddle l))
    (Q : ProbabilityMeasure (PointMeasure ℝ≥0)) (hQ : IsPoissonPointProcessLaw ℝ≥0 quadraticLengthIntensity Q) :
    LawConverges (fun g => wpProbability G g (n g)) (fun _ X => allTypeScorePoint H X s) Q id := by
  apply pointMeasure_vague_of_semiring_count_laws_proved ℝ≥0 _ _
    (WP.Spectral.wpProbability_eventually_probability P G n
      ((pants_fast_cusps_tendsto_atTop n hn).eventually_ge_atTop 1))
    (Eventually.of_forall (fun g => finiteTypeScorePoint_aemeasurable H s (n g-1) _))
    quadraticLengthIntensity nnrealRationalWindows (nnrealRationalWindows_basis _) Q hQ
  intro d B hB hdis
  choose ab hab using hB
  have he : B = fun j => nnrealRationalWindow (ab j).1 (ab j).2 := by
    funext j
    exact (hab j).symm
  subst B
  let lo j := min (Real.toNNReal (ab j).1) (Real.toNNReal (ab j).2)
  let hi j := Real.toNNReal (ab j).2
  have hx : (fun g (X : G.Moduli g (n g) (fun _ => 0)) => windowCountVector ℝ≥0
      (fun j => nnrealRationalWindow (ab j).1 (ab j).2) (allTypeScorePoint H X s)) =
      (fun g (X : G.Moduli g (n g) (fun _ => 0)) j =>
        (allTypeScorePoint H X s).count ℝ≥0 (lengthIocWindow (lo j) (hi j))) := by
    funext g X j
    exact pointMeasure_count_rational_window_eq_canonical_Ioc _
      (finiteTypeScorePoint_zero H X s (n g-1)) _ _
  have hr : windowRates ℝ≥0 quadraticLengthIntensity
      (fun j => nnrealRationalWindow (ab j).1 (ab j).2) =
      (fun j => Real.toNNReal ((hi j : ℝ)^2-(lo j : ℝ)^2)) := by
    funext j
    simp only [windowRates,quadraticLengthIntensity_rational_window,ENNReal.ofReal,ENNReal.toNNReal_coe]
    rfl
  change LawConverges (fun g => wpProbability G g (n g))
    (fun g (X : G.Moduli g (n g) (fun _ => 0)) => windowCountVector ℝ≥0
      (fun j => nnrealRationalWindow (ab j).1 (ab j).2) (allTypeScorePoint H X s)) _ _
  rw [hx,hr]
  exact original_all_type_score_Ioc_counts_poisson H T C MI n hn M hM hDensity l hlf hl s hNorm
    lo hi (fun _ => min_le_right _ _) (rational_windows_canonical_Ioc_disjoint _ _ hdis)

end WP.V5.Stage1.SupercriticalPlanarScore
