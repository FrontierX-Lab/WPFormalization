import Papers.WP.Proof.Spectral.CriticalMatching.LiteralCutTransplant.WPMovingVagueBasis
import Papers.WP.Proof.Probability.PoissonMeanVariance
import Papers.WP.Proof.Probability.AlmostSureContinuousMapping
import Papers.WP.Proof.Spectral.CriticalMatching.LiteralCutTransplant.ResidualVagueTransfer
import Papers.WP.Proof.Spectral.CriticalMatching.LiteralCutTransplant.NativeMovingBinLocalization

/-! The finite bins and thin endpoint margins in Appendix K.3.
All probabilities refer to the original limiting deficit process. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 0

universe u

namespace WP.V5.Stage1.LiteralCutTransplant

open Set Filter MeasureTheory ProbabilityTheory TopologicalSpace WP.Probability WP.Probability.PoissonIntegral
open WP.V5.Spectral.HeckeScalarProof WP.V5.Task2.CriticalMoving
open scoped ENNReal NNReal _root_.Topology

private theorem poisson_window_double_hit_real_le
    (r : ℝ≥0) : (poissonMeasure r).real (Ici 2) ≤ (r:ℝ)^2/2 := by
  let μ := poissonMeasure r
  have h₂ : Integrable (fun n : ℕ => (n:ℝ)^2) μ := by
    exact (poisson_natCast_memLp r 2).integrable_sq
  have h₁ : Integrable (fun n : ℕ => (n:ℝ)) μ := poisson_natCast_integrable r
  have hI : Integrable (fun n : ℕ => ((n:ℝ)^2-(n:ℝ))/2) μ := (h₂.sub h₁).div_const 2
  have hM (n : ℕ) : (Ici 2).indicator (1 : ℕ → ℝ) n ≤ ((n:ℝ)^2-(n:ℝ))/2 := by
    by_cases hh : n ∈ Ici (2:ℕ)
    · rw [indicator_of_mem hh]
      have hx : (2:ℝ) ≤ n := by exact_mod_cast hh
      have hh := mul_nonneg (sub_nonneg.mpr hx) (show 0≤(n:ℝ)+1 by positivity)
      norm_num
      nlinarith only [hh]
    · rw [indicator_of_notMem hh]
      have he : n=0 ∨ n=1 := by change ¬ 2≤n at hh; omega
      rcases he with rfl | rfl <;> norm_num
  calc
    μ.real (Ici 2) = ∫ n, (Ici 2).indicator (1 : ℕ → ℝ) n ∂μ :=
      (integral_indicator_one measurableSet_Ici).symm
    _ ≤ ∫ n : ℕ, ((n:ℝ)^2-(n:ℝ))/2 ∂μ :=
      integral_mono ((integrable_const (1:ℝ)).indicator measurableSet_Ici) hI hM
    _ = _ := by
      rw [integral_div,integral_sub h₂ h₁,poisson_natCast_second,poisson_natCast_mean]
      ring


/-- The probability of hitting an endpoint margin is bounded by its exact
intensity, while a double hit in a bin costs the square of its intensity. -/
theorem moving_edge_poisson_bin_bad_probability_le (W : RelCompactBorelWindow EdgeDeficit) :
    (movingEdgePoissonLaw : Measure (PointMeasure EdgeDeficit)).real {ξ | 1 ≤ ξ.count EdgeDeficit W} ≤ movingEdgeIntensity.real W.carrier ∧
    (movingEdgePoissonLaw : Measure (PointMeasure EdgeDeficit)).real {ξ | 2 ≤ ξ.count EdgeDeficit W} ≤ (movingEdgeIntensity.real W.carrier)^2/2 := by
  let r := (movingEdgeIntensity W.carrier).toNNReal
  have hLaw := poisson_pointMeasure_window_count_hasLaw EdgeDeficit movingEdgeIntensity movingEdgePoissonLaw
    movingEdgePoissonLaw_isPoisson W
  have hHit (j : ℕ) : (movingEdgePoissonLaw : Measure (PointMeasure EdgeDeficit)).real {ξ | j ≤ ξ.count EdgeDeficit W} = (poissonMeasure r).real (Ici j) := by
    simp only [measureReal_def]
    congr 1
    rw [←hLaw.map_eq,Measure.map_apply_of_aemeasurable hLaw.aemeasurable measurableSet_Ici]
    rfl
  rw [hHit 1,hHit 2]
  refine ⟨?_,poisson_window_double_hit_real_le r⟩
  have hOne (n : ℕ) : (Ici 1).indicator (1 : ℕ→ℝ) n ≤ (n : ℝ) := by
    by_cases hn : n∈Ici (1:ℕ)
    · rw [indicator_of_mem hn,Pi.one_apply]
      exact_mod_cast hn
    · rw [indicator_of_notMem hn]
      exact Nat.cast_nonneg n
  rw [←integral_indicator_one measurableSet_Ici,←show (r:ℝ)=movingEdgeIntensity.real W.carrier from rfl,
    ←poisson_natCast_mean]
  exact integral_mono ((integrable_const (1:ℝ)).indicator measurableSet_Ici) (poisson_natCast_integrable r) hOne

/-- The exact positive moving interval has a uniform intensity-per-length
bound on each compact range away from zero. -/
theorem moving_edge_interval_rate_le (a l r : ℝ) (ha : 0<a) (hl : a≤l) (hr : l≤r) :
    movingEdgeIntensity.real (movingDeficitWindow l r (ha.trans_le hl)).carrier ≤ edgeIntensityConstant/a^2*(r-l) := by
  have hκ : 0≤edgeIntensityConstant := by unfold edgeIntensityConstant; positivity
  have hl₀ := ha.trans_le hl
  have hr₀ := hl₀.trans_le hr
  change movingEdgeIntensity.real {x | l≤x.val ∧ x.val<r} ≤ _
  rw [movingEdgeIntensity_half_open_interval _ _ hl₀ hr]
  have hIdentity : edgeIntensityConstant/l-edgeIntensityConstant/r =
      edgeIntensityConstant/(l*r)*(r-l) := by field_simp [hl₀.ne',hr₀.ne']
  rw [hIdentity]
  apply mul_le_mul_of_nonneg_right _ (sub_nonneg.mpr hr)
  exact div_le_div_of_nonneg_left hκ (sq_pos_of_pos ha)
    (by rw [pow_two]; exact mul_le_mul hl (hl.trans hr) ha.le hl₀.le)

variable {Ω : ℕ → Type u} [∀ g, MeasurableSpace (Ω g)]

/-- The original vague law gives convergence of the probabilities of any
fixed finite-bin count threshold. Half-open endpoints are null for (16.4). -/
theorem moving_edge_actual_count_threshold_probability
    (μ : (g : ℕ) → Measure (Ω g)) (X : (g : ℕ) → Ω g → PointMeasure EdgeDeficit)
    (hμ : ∀ᶠ g in atTop, IsProbabilityMeasure (μ g)) (hX : ∀ g, Measurable (X g))
    (hLaw : LawConverges μ X (movingEdgePoissonLaw : Measure (PointMeasure EdgeDeficit)) id) (a b : ℝ) (ha : 0<a) (j : ℕ) :
    let W := movingDeficitWindow a b ha
    Tendsto (fun g => (μ g).real {ω | j ≤ (X g ω).count EdgeDeficit W}) atTop
      (𝓝 ((movingEdgePoissonLaw : Measure (PointMeasure EdgeDeficit)).real {ξ | j ≤ ξ.count EdgeDeficit W})) := by
  let W := movingDeficitWindow a b ha
  let C (ξ : PointMeasure EdgeDeficit) := ξ.count EdgeDeficit W
  let : MetrizableSpace (PointMeasure EdgeDeficit) := (pointMeasure_vague_metrizable_secondCountable EdgeDeficit).1
  let : SecondCountableTopology (PointMeasure EdgeDeficit) := (pointMeasure_vague_metrizable_secondCountable EdgeDeficit).2
  have hMeas : Measurable C := pointMeasure_vague_count_measurable W
  have hFront : ∀ᵐ ξ ∂(movingEdgePoissonLaw : Measure (PointMeasure EdgeDeficit)), ξ.toMeasure (frontier W.carrier)=0 := by
    have hB : MeasurableSet (frontier W.carrier) := isClosed_frontier.measurableSet
    apply (lintegral_eq_zero_iff (pointMeasure_borel_eval_measurable hB)).mp
    rw [poisson_pointMeasure_lintegral_eval EdgeDeficit movingEdgeIntensity movingEdgePoissonLaw movingEdgePoissonLaw_isPoisson _ hB]
    exact movingDeficitWindow_frontier_null a b ha
  have hAt : ∀ᵐ ξ ∂(movingEdgePoissonLaw : Measure (PointMeasure EdgeDeficit)), ContinuousAt C (id ξ) := by
    filter_upwards [hFront] with ξ hξ
    exact edgeDeficit_count_continuousAt W ξ hξ
  have hCount := lawConverges_comp_of_eventually_ae_continuous μ X (movingEdgePoissonLaw : Measure (PointMeasure EdgeDeficit)) id C hμ
    (Eventually.of_forall (fun g => (hX g).aemeasurable)) aemeasurable_id hMeas hAt hLaw
  let I : ℕ → ℝ := (Ici j).indicator 1
  let test := BoundedContinuousFunction.mkOfBound ⟨I,continuous_of_discreteTopology⟩ 1 (by
    intro n m
    by_cases hn : n∈Ici j <;> by_cases hm : m∈Ici j <;>
      norm_num [I,Set.indicator,hn,hm,Real.dist_eq])
  have ht := hCount test
  have he (g : ℕ) : (∫ ω, test (C (X g ω)) ∂μ g) = (μ g).real {ω | j≤C (X g ω)} := by
    change (∫ ω, I (C (X g ω)) ∂μ g) = _
    have hA : MeasurableSet {ω | j≤C (X g ω)} :=
      (measurableSet_le measurable_const (hMeas.comp (hX g)))
    change (∫ ω, ({ω | j≤C (X g ω)} : Set (Ω g)).indicator 1 ω ∂μ g) = _
    exact integral_indicator_one hA
  have hq : (∫ ξ, test (C (id ξ)) ∂(movingEdgePoissonLaw : Measure (PointMeasure EdgeDeficit))) = (movingEdgePoissonLaw : Measure (PointMeasure EdgeDeficit)).real {ξ | j≤ C ξ} := by
    change (∫ ξ, ({ξ | j≤C ξ} : Set (PointMeasure EdgeDeficit)).indicator 1 ξ ∂(movingEdgePoissonLaw : Measure (PointMeasure EdgeDeficit))) = _
    exact integral_indicator_one (measurableSet_le measurable_const hMeas)
  simpa only [he,hq] using ht

/-- The exceptional set used in Appendix K.3 on the actual deficit measure.
A full bin with at least two points or a nonempty endpoint margin is bad. -/
def movingEdgeBinMarginBad {d : ℕ} (b : Fin (d+1) → ℝ) (δ : ℝ)
    (ξ : PointMeasure EdgeDeficit) : Prop :=
  (∃ i : Fin d, (2:ℝ≥0∞) ≤ ξ.toMeasure {x | b i.castSucc≤x.val ∧ x.val<b i.succ}) ∨
  (∃ i : Fin (d+1), (1:ℝ≥0∞) ≤ ξ.toMeasure {x | b i-δ≤x.val ∧ x.val<b i+δ})

/-- The exact closed-tail count matching in (K.19), at both endpoints
of an occupied good bin, must produce a one-count actual spectral bin. -/
theorem moving_edge_occupied_bin_closed_tail_successor {d : ℕ} (b : Fin (d+1) → ℝ) (δ : ℝ)
    (ξ : PointMeasure EdgeDeficit) (hGood : ¬movingEdgeBinMarginBad b δ ξ)
    (i : Fin d) (x : EdgeDeficit) (hAtom : 1 ≤ ξ.toMeasure {x})
    (hx : x.val ∈ Ico (b i.castSucc) (b i.succ)) (hPos : 0 < b i.castSucc) :
    ξ.toMeasure {z | b i.castSucc ≤ z.val} = ξ.toMeasure {z | b i.succ ≤ z.val} + 1 := by
  let W := movingDeficitWindow (b i.castSucc) (b i.succ) hPos
  let U : Set EdgeDeficit := {z | b i.succ ≤ z.val}
  have hC : ξ.toMeasure W.carrier = (ξ.count EdgeDeficit W : ℝ≥0∞) :=
    PointMeasure.count_spec EdgeDeficit ξ W
  have hlo : (1:ℝ≥0∞) ≤ ξ.toMeasure W.carrier :=
    hAtom.trans (measure_mono (singleton_subset_iff.mpr hx))
  have hhi : ξ.toMeasure W.carrier < (2:ℝ≥0∞) := by
    by_contra! hh
    exact hGood (Or.inl ⟨i,hh⟩)
  have hn : ξ.count EdgeDeficit W = 1 := by
    rw [hC] at hlo hhi
    have hn₁ : 1 ≤ ξ.count EdgeDeficit W := by exact_mod_cast hlo
    have hn₂ : ξ.count EdgeDeficit W < 2 := by exact_mod_cast hhi
    omega
  have hSplit : {z : EdgeDeficit | b i.castSucc ≤ z.val} = W.carrier ∪ U := by
    ext z
    change b i.castSucc ≤ z.val ↔ (b i.castSucc ≤ z.val ∧ z.val < b i.succ) ∨ b i.succ ≤ z.val
    constructor
    · intro hz
      exact (lt_or_ge z.val (b i.succ)).imp (fun hh => ⟨hz,hh⟩) id
    · exact fun h => h.elim And.left (fun hu => hx.1.trans (hx.2.le.trans hu))
  have hd : Disjoint W.carrier U := by
    apply Set.disjoint_left.mpr
    intro z hz hu
    exact hz.2.not_ge hu
  have hU : MeasurableSet U := measurableSet_le measurable_const measurable_subtype_coe
  rw [hSplit,measure_union hd hU,hC,hn,Nat.cast_one,add_comm]

/-- An actual atom away from both thin endpoint margins is at distance
at least `δ*c²` from both ends of the original moving spectral bin. -/
theorem moving_edge_bin_model_energy_band {d : ℕ} (b : Fin (d+1) → ℝ) (δ : ℝ) (hδ : 0 ≤ δ)
    (ξ : PointMeasure EdgeDeficit) (hGood : ¬movingEdgeBinMarginBad b δ ξ)
    (i : Fin d) (x : EdgeDeficit) (hAtom : 1 ≤ ξ.toMeasure {x})
    (hx : x.val ∈ Ico (b i.castSucc) (b i.succ)) (c β : ℝ) (hc : 0 < c)
    (hβ : x.val=(1/4-β)/c^2) (hNonneg : 0 ≤ 1/4-b i.succ*c^2) :
    β ∈ Icc (max (1/4-b i.succ*c^2) 0+δ*c^2) ((1/4-b i.castSucc*c^2)-δ*c^2) := by
  have hAway (j : Fin (d+1)) : ¬(b j-δ ≤ x.val ∧ x.val < b j+δ) := by
    intro h
    apply hGood
    right
    exact ⟨j,hAtom.trans (measure_mono (singleton_subset_iff.mpr h))⟩
  have hL : b i.castSucc+δ ≤ x.val := by
    by_contra! he
    exact hAway i.castSucc ⟨(sub_le_self _ hδ).trans hx.1,he⟩
  have hR : x.val ≤ b i.succ-δ := by
    by_contra! he
    exact hAway i.succ ⟨he.le,hx.2.trans_le (le_add_of_nonneg_right hδ)⟩
  rw [hβ] at hL hR
  rw [max_eq_left hNonneg]
  exact ⟨by nlinarith only [(div_le_iff₀ (sq_pos_of_pos hc)).mp hR],
    by nlinarith only [(le_div_iff₀ (sq_pos_of_pos hc)).mp hL]⟩

/-- The bins in K.3 can have arbitrarily small energy mesh and exceptional
probability. This chooses them explicitly on the original `[a,b]` from
its positive lower endpoint and the (16.4) Poisson intensity. -/
theorem moving_edge_exists_small_mesh_isolated_bins
    (μ : (g : ℕ) → Measure (Ω g)) (X : (g : ℕ) → Ω g → PointMeasure EdgeDeficit)
    [∀ g, IsFiniteMeasure (μ g)]
    (hμ : ∀ᶠ g in atTop, IsProbabilityMeasure (μ g)) (hX : ∀ g, Measurable (X g))
    (hLaw : LawConverges μ X (movingEdgePoissonLaw : Measure (PointMeasure EdgeDeficit)) id)
    (a b η ε : ℝ) (ha : 0<a) (hab : a<b) (hη : 0 < η) (hε : 0 < ε) :
    ∃ (d : ℕ) (s : Fin (d+1) → ℝ) (δ : ℝ),
      StrictMono s ∧ s 0=a ∧ s (Fin.last d)=b ∧ 0<δ ∧ δ<a/2 ∧
      (∀ i : Fin d, s i.succ - s i.castSucc < η) ∧
      ∀ᶠ g in atTop, (μ g).real {ω | movingEdgeBinMarginBad s δ (X g ω)} < ε := by
  let L := b-a
  let C := edgeIntensityConstant/(a/2)^2
  have hL : 0<L := sub_pos.mpr hab
  have hC : 0<C := by dsimp [C,edgeIntensityConstant]; positivity
  obtain ⟨d,hd⟩ := exists_nat_gt (max 1 (max (L/η) ((C*L)^2/ε)))
  have hd₀ : 0<(d:ℝ) := zero_lt_one.trans ((le_max_left _ _).trans_lt hd)
  have hdMesh : L/η<(d:ℝ) := ((le_max_left _ _).trans (le_max_right _ _)).trans_lt hd
  have hdErr : (C*L)^2/ε<(d:ℝ) := ((le_max_right _ _).trans (le_max_right _ _)).trans_lt hd
  have hMesh : L/(d:ℝ) < η := (div_lt_iff₀ hd₀).mpr (by
    simpa only [mul_comm η] using (div_lt_iff₀ hη).mp hdMesh)
  let δ := min (a/4) (ε/(8*C*((d:ℝ)+1)))
  have hδ : 0<δ := lt_min (by positivity) (by positivity)
  have hδa : δ<a/2 := (min_le_left _ _).trans_lt (by linarith)
  let s (i : Fin (d+1)) := a+(i.val:ℝ)*(L/d)
  have hs : StrictMono s := by
    intro i j hij
    have h : (i.val:ℝ) < (j.val:ℝ) := by exact_mod_cast (show i.val < j.val from hij)
    exact add_lt_add_right (mul_lt_mul_of_pos_right h (div_pos hL hd₀)) a
  have hs₀ : s 0=a := by simp [s]
  have hs₁ : s (Fin.last d)=b := by
    dsimp [s,Fin.last]
    have hh : (d:ℝ)*(L/d)=L := by field_simp [hd₀.ne']
    rw [hh]
    dsimp [L]
    ring
  have hsA (i : Fin (d+1)) : a ≤ s i := le_add_of_nonneg_right (by positivity)
  have hWidth (i : Fin d) : s i.succ - s i.castSucc=L/d := by
    simp only [s,Fin.val_succ,Fin.val_castSucc,Nat.cast_add,Nat.cast_one]
    ring
  have hLeft (i : Fin d) : 0<s i.castSucc := ha.trans_le (hsA _)
  have hMargin₀ (i : Fin (d+1)) : a/2 ≤ s i-δ := by linarith only [hsA i,hδa]
  have hMargin (i : Fin (d+1)) : 0<s i-δ := (by linarith : 0<a/2).trans_le (hMargin₀ i)
  let bins (i : Fin d) := movingDeficitWindow (s i.castSucc) (s i.succ) (hLeft i)
  let marg (i : Fin (d+1)) := movingDeficitWindow (s i-δ) (s i+δ) (hMargin i)
  let A (i : Fin d) (ξ : PointMeasure EdgeDeficit) := 2≤ξ.count EdgeDeficit (bins i)
  let M (i : Fin (d+1)) (ξ : PointMeasure EdgeDeficit) := 1≤ξ.count EdgeDeficit (marg i)
  have hA (i : Fin d) : movingEdgeIntensity.real (bins i).carrier ≤ C*(L/d) := by
    simpa only [C,hWidth] using moving_edge_interval_rate_le (a/2) (s i.castSucc) (s i.succ)
      (by positivity) (by linarith only [hsA i.castSucc,ha]) (by rw [← sub_nonneg,hWidth]; positivity)
  have hM (i : Fin (d+1)) : movingEdgeIntensity.real (marg i).carrier ≤ C*(2*δ) := by
    simpa only [C,show ∀ r : ℝ, r+δ-(r-δ)=2*δ from fun _ => by ring] using
      moving_edge_interval_rate_le (a/2) (s i-δ) (s i+δ) (by positivity) (hMargin₀ i) (by linarith)
  have hQbins : (∑ i,(movingEdgePoissonLaw : Measure (PointMeasure EdgeDeficit)).real {ξ | A i ξ}) < ε/2 := by
    calc
      _ ≤ ∑ _ : Fin d,(C*(L/d))^2/2 := by
        apply Finset.sum_le_sum
        intro i _
        exact (moving_edge_poisson_bin_bad_probability_le (bins i)).2.trans
          (div_le_div_of_nonneg_right (pow_le_pow_left₀ measureReal_nonneg (hA i) 2) (by norm_num))
      _ = (C*L)^2/(2*(d:ℝ)) := by
        simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
        field_simp [hd₀.ne']
      _ < ε/2 := (div_lt_iff₀ (by positivity)).mpr (by
        convert (div_lt_iff₀ hε).mp hdErr using 1
        ring)
  have hQmarg : (∑ i,(movingEdgePoissonLaw : Measure (PointMeasure EdgeDeficit)).real {ξ | M i ξ}) ≤ ε/4 := by
    calc
      _ ≤ ∑ _ : Fin (d+1),C*(2*δ) := by
        exact Finset.sum_le_sum (fun i _ => (moving_edge_poisson_bin_bad_probability_le (marg i)).1.trans (hM i))
      _ = ((d:ℝ)+1)*(C*(2*δ)) := by simp
      _ = δ*(8*C*((d:ℝ)+1))/4 := by ring
      _ ≤ ε/4 := by
        have hh := (le_div_iff₀ (show 0 < 8*C*((d:ℝ)+1) by positivity)).mp
          (show δ ≤ ε/(8*C*((d:ℝ)+1)) from min_le_right (a/4) _)
        exact div_le_div_of_nonneg_right hh (by norm_num)
  have hSeqA (i : Fin d) : Tendsto (fun g => (μ g).real {ω | A i (X g ω)}) atTop
      (𝓝 ((movingEdgePoissonLaw : Measure (PointMeasure EdgeDeficit)).real {ξ | A i ξ})) :=
    moving_edge_actual_count_threshold_probability μ X hμ hX hLaw _ _ (hLeft i) 2
  have hSeqM (i : Fin (d+1)) : Tendsto (fun g => (μ g).real {ω | M i (X g ω)}) atTop
      (𝓝 ((movingEdgePoissonLaw : Measure (PointMeasure EdgeDeficit)).real {ξ | M i ξ})) :=
    moving_edge_actual_count_threshold_probability μ X hμ hX hLaw _ _ (hMargin i) 1
  have hSeq := (tendsto_finsetSum Finset.univ (fun i _ => hSeqA i)).add
    (tendsto_finsetSum Finset.univ (fun i _ => hSeqM i))
  refine ⟨d,s,δ,hs,hs₀,hs₁,hδ,hδa,fun i => hWidth i ▸ hMesh,?_⟩
  filter_upwards [hSeq.eventually_lt_const (by linarith only [hQbins,hQmarg,hε] : _ < ε)] with g hg
  have hEq : {ω | movingEdgeBinMarginBad s δ (X g ω)} =
      ((⋃ i,{ω | A i (X g ω)}) ∪ (⋃ i,{ω | M i (X g ω)})) := by
    ext ω
    simp only [movingEdgeBinMarginBad,Set.mem_ofPred_eq,Set.mem_union,Set.mem_iUnion,A,M]
    have hb (i : Fin d) : (X g ω).toMeasure {x | s i.castSucc≤x.val ∧ x.val<s i.succ} =
        ((X g ω).count EdgeDeficit (bins i):ℝ≥0∞) := PointMeasure.count_spec EdgeDeficit (X g ω) (bins i)
    have hm (i : Fin (d+1)) : (X g ω).toMeasure {x | s i-δ≤x.val ∧ x.val<s i+δ} =
        ((X g ω).count EdgeDeficit (marg i):ℝ≥0∞) := PointMeasure.count_spec EdgeDeficit (X g ω) (marg i)
    simp only [hb,hm,←Nat.cast_ofNat (R := ℝ≥0∞),←Nat.cast_one (R := ℝ≥0∞),Nat.cast_le]
  rw [hEq]
  exact ((measureReal_union_le _ _).trans
    (add_le_add (measureReal_iUnion_fintype_le _) (measureReal_iUnion_fintype_le _))).trans_lt hg

open WP.Geometry.HyperbolicModel
open WP.V5.Task2.CriticalMoving.PartialSpectral WP.V5.Task2.CriticalMoving.Next
open WP.V5.Spectral.FunnelModes WP.V5.Spectral.FunnelSmallSpectrumProof
open scoped UpperHalfPlane MatrixGroups

/-- On the original surface a true K.17 trial at a good model atom is
matched to its unique actual mode, provided the (K.19) counts agree at
the two endpoints. The endpoint margin and one-count hypothesis needed
for the spectral theorem are consequences of this same model bin. -/
theorem actual_native_K17_good_bin_eigenfunction
    (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
    (hG : GraphSingleValued (ActualOperator.closedDifferentialGraph Δ))
    [IsFiniteMeasure (ActualPDE.surfaceArea Δ)]
    (hnc : ¬IsCompact (univ : Set (ActualPDE.Surface Δ)))
    (V : Set (OrbitSurface Δ)) (g : ℕ) (c a β w : ℝ) (hc : 0 < c) (ha : 0 < a)
    {d : ℕ} (b : Fin (d+1) → ℝ) (i : Fin d) (ρ η : ℝ) (hρ : 0 < ρ)
    (hLower : a ≤ b i.castSucc) (hWidth : b i.succ - b i.castSucc ≤ η)
    (hNonneg : 0 ≤ 1/4-b i.succ*c^2)
    (ξ : PointMeasure EdgeDeficit) (hGood : ¬movingEdgeBinMarginBad b ρ ξ)
    (x : EdgeDeficit) (hAtom : 1 ≤ ξ.toMeasure {x})
    (hx : x.val ∈ Ico (b i.castSucc) (b i.succ)) (hβ : x.val=(1/4-β)/c^2)
    (hMatch₀ : ActualOperator.lowEnergyMeasure Δ hG {e | e.val ≤ 1/4-b i.castSucc*c^2} =
      ξ.toMeasure {y | b i.castSucc ≤ y.val})
    (hMatch₁ : ActualOperator.lowEnergyMeasure Δ hG {e | e.val ≤ 1/4-b i.succ*c^2} =
      ξ.toMeasure {y | b i.succ ≤ y.val})
    (hTrial : ActualNativeMovingFunnelTrial Δ V g c a β w) :
    let K := 4 * Real.sqrt 40 * uniformFunnelCutoffConstant
    let q := K * Real.exp (-Real.sqrt a * (2 + Real.sqrt (c * Real.log g)))
    let m := Real.sqrt (1-Real.exp (-4*Real.sqrt a))
    2*(q/(ρ*m)) < 1 →
    ∃ (U : Set (OrbitSurface Δ)) (p φ : ActualOperator.H Δ) (e : ActualOperator.LowEnergy),
      MeasurableSet U ∧ U ⊆ V ∧
      OrbitSurface.area Δ U ≤ ENNReal.ofReal (2*Real.pi) +
        ENNReal.ofReal (w * Real.sinh (edgeRadius g c+edgeTransition c)) ∧
      (∀ᵐ y ∂OrbitSurface.area Δ, y ∉ U → p y=0) ∧
      p ∈ (ActualOperator.laplacian Δ hG).domain ∧ ‖p‖ = 1 ∧
      e.val ∈ Ioc (1/4-b i.succ*c^2) (1/4-b i.castSucc*c^2) ∧
      0 < e.val ∧ |e.val-β| ≤ η*c^2 ∧
      φ ∈ eigenspace (ActualOperator.laplacian Δ hG) e.val ∧ ‖φ‖ = 1 ∧
      Module.finrank ℂ (eigenspace (ActualOperator.laplacian Δ hG) e.val) = 1 ∧
      ‖p-φ‖ ≤ 4*(q/(ρ*m)) ∧
      OrbitSurface.area Δ V ≤ ENNReal.ofReal (2*Real.pi) + ENNReal.ofReal (w*Real.sinh (edgeGoodRadius g c)) ∧
      NormalizedTransplantedK17GroundState Δ V g c β w p := by
  dsimp only
  intro hSmall
  let s := 1/4-b i.succ*c^2
  let t := 1/4-b i.castSucc*c^2
  have hb : 0 < b i.castSucc := ha.trans_le hLower
  have ht : t < 1/4 := sub_lt_self _ (mul_pos hb (sq_pos_of_pos hc))
  have hDef : a*c^2 ≤ 1/4-β := by
    apply (le_div_iff₀ (sq_pos_of_pos hc)).mp
    rw [←hβ]
    exact hLower.trans hx.1
  have hBand : β ∈ Icc (max s 0+ρ*c^2) (t-ρ*c^2) :=
    moving_edge_bin_model_energy_band b ρ hρ.le ξ hGood i x hAtom hx c β hc hβ hNonneg
  have hCount : ActualOperator.lowEnergyMeasure Δ hG {e | e.val ≤ t} =
      ActualOperator.lowEnergyMeasure Δ hG {e | e.val ≤ s} + 1 := by
    change ActualOperator.lowEnergyMeasure Δ hG {e | e.val ≤ 1/4-b i.castSucc*c^2} =
      ActualOperator.lowEnergyMeasure Δ hG {e | e.val ≤ 1/4-b i.succ*c^2} + 1
    rw [hMatch₀,hMatch₁]
    exact moving_edge_occupied_bin_closed_tail_successor b ρ ξ hGood i x hAtom hx hb
  obtain ⟨U,p,φ,e,hU,hUV,hArea,hSupp,hpDom,hpNorm,he,hEpos,hGap,hφ,hφNorm,hRank,hErr,hVArea,hGround⟩ :=
    actual_native_K17_bin_eigenfunction Δ hG hnc V g c a β w s t ρ hc ha hρ ht hDef hBand hCount hTrial hSmall
  have hScale : t-s ≤ η*c^2 := by
    calc
      t-s = (b i.succ-b i.castSucc)*c^2 := by dsimp only [s,t]; ring
      _ ≤ η*c^2 := mul_le_mul_of_nonneg_right hWidth (sq_nonneg c)
  exact ⟨U,p,φ,e,hU,hUV,hArea,hSupp,hpDom,hpNorm,he,hEpos,hGap.trans hScale,hφ,hφNorm,hRank,
    hErr,hVArea,hGround⟩

end WP.V5.Stage1.LiteralCutTransplant
