import Mathlib.Probability.BrownianMotion.Basic

/-! The unit-time Brownian reflection principle. Reflection of the terminal
value preserves its joint law with the observations up to a fixed time.
On finite dyadic grids this applies separately at each first crossing.
Uniform continuity removes the grid overshoot in the continuous limit. -/

noncomputable section

set_option maxHeartbeats 600000

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology

namespace WP.Probability.BrownianReflection

/-- The terminal value can be reflected across the last observed value,
simultaneously with any finite sample from its past. -/
private theorem finite_past_endpoint_reflection {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (B : ℝ≥0 → Ω → ℝ) (hB : IsBrownianReal B μ)
    (k : ℕ) (T : Fin (k+1) → ℝ≥0) (hT : Monotone T) (hLast : T (Fin.last k) ≤ 1) :
    μ.map (fun ω => ((fun i => B (T i) ω), B 1 ω)) =
      μ.map (fun ω => ((fun i => B (T i) ω), 2*B (T (Fin.last k)) ω - B 1 ω)) := by
  let τ := T (Fin.last k)
  let past (ω : Ω) (i : Fin (k+1)) := B (T i) ω
  let W (ω : Ω) := B 1 ω - B τ ω
  let read (p : Iic τ → ℝ) (i : Fin (k+1)) := p ⟨T i, hT (Fin.le_last i)⟩
  have hRead : Measurable read := Measurable.of_eval fun _ => measurable_pi_apply _
  have hPast : AEMeasurable past μ := AEMeasurable.of_eval fun i => hB.aemeasurable (T i)
  have hW : AEMeasurable W μ := (hB.aemeasurable 1).sub (hB.aemeasurable τ)
  have hTime : τ + (1-τ) = 1 := by
    rw [add_comm, tsub_add_cancel_of_le hLast]
  have hIndep : IndepFun past W μ := by
    have h := (hB.toIsPreBrownianReal.indepFun_shift τ).comp
      (measurable_pi_apply (1-τ)) hRead
    change IndepFun (fun ω => B (τ+(1-τ)) ω - B τ ω) past μ at h
    rw [hTime] at h
    exact h.symm
  have hNeg : AEMeasurable (fun ω => -W ω) μ := hW.neg
  have hFlip : IndepFun past (fun ω => -W ω) μ :=
    hIndep.comp measurable_id measurable_neg
  have hSym : μ.map W = μ.map (fun ω => -W ω) := by
    have hForward := (hB.toIsPreBrownianReal.hasLaw_sub 1 τ).map_eq
    have hBackward := (hB.toIsPreBrownianReal.hasLaw_sub τ 1).map_eq
    change μ.map W = _ at hForward
    rw [show (B τ - B 1) = (fun ω => -W ω) from funext fun ω => by
      simp only [Pi.sub_apply, W, neg_sub]] at hBackward
    exact hForward.trans ((congrArg (gaussianReal 0) (nndist_comm 1 τ)).trans hBackward.symm)
  have hJoint : μ.map (fun ω => (past ω, W ω)) =
      μ.map (fun ω => (past ω, -W ω)) := by
    rw [hIndep.map_prod_eq_prod_map_map hPast hW,
      hFlip.map_prod_eq_prod_map_map hPast hNeg, hSym]
  let terminal (p : (Fin (k+1) → ℝ) × ℝ) := (p.1, p.1 (Fin.last k) + p.2)
  have hTerminal : Measurable terminal :=
    measurable_fst.prodMk (((measurable_pi_apply (Fin.last k)).comp measurable_fst).add measurable_snd)
  have h := congrArg (Measure.map terminal) hJoint
  rw [AEMeasurable.map_map_of_aemeasurable hTerminal.aemeasurable (hPast.prodMk hW),
    AEMeasurable.map_map_of_aemeasurable hTerminal.aemeasurable (hPast.prodMk hNeg)] at h
  have h₁ : terminal ∘ (fun ω => (past ω, W ω)) = fun ω => (past ω, B 1 ω) := by
    funext ω
    apply Prod.ext
    · rfl
    · dsimp [terminal, past, τ, W]
      ring
  have h₂ : terminal ∘ (fun ω => (past ω, -W ω)) =
      fun ω => (past ω, 2*B τ ω - B 1 ω) := by
    funext ω
    apply Prod.ext
    · rfl
    · dsimp [terminal, past, τ, W]
      ring
  simpa only [h₁, h₂, past, τ] using h

variable {Ω : Type*} [MeasurableSpace Ω]
variable (μ : Measure Ω) [hμ : IsProbabilityMeasure μ]
variable (B : ℝ≥0 → Ω → ℝ) (hB : IsBrownianReal B μ)

private def gridTime (N j : ℕ) : ℝ≥0 := (j : ℝ≥0)/(N : ℝ≥0)

private lemma gridTime_mono (N : ℕ) : Monotone (gridTime N) := by
  intro i j hij
  exact div_le_div_of_nonneg_right (by exact_mod_cast hij) zero_le

private lemma gridTime_zero (N : ℕ) : gridTime N 0 = 0 := by simp [gridTime]

private lemma gridTime_last {N : ℕ} (hN : 0 < N) : gridTime N N = 1 := by
  simp [gridTime, Nat.ne_of_gt hN]

private def gridSample (N k : ℕ) (ω : Ω) (j : Fin (k+1)) : ℝ :=
  B (gridTime N j) ω

include hB in
omit hμ in
private lemma gridSample_aemeasurable (N k : ℕ) : AEMeasurable (gridSample B N k) μ :=
  AEMeasurable.of_eval fun j => hB.aemeasurable (gridTime N j)

private def firstPrefix (a : ℝ) (k : ℕ) : Set (Fin (k+1) → ℝ) :=
  {x | x (Fin.last k) < -a ∧ ∀ j : Fin k, -a ≤ x j.castSucc}

private lemma firstPrefix_measurable (a : ℝ) (k : ℕ) : MeasurableSet (firstPrefix a k) := by
  rw [show firstPrefix a k =
      (fun x : Fin (k+1) → ℝ => x (Fin.last k)) ⁻¹' Iio (-a) ∩
      ⋂ j : Fin k, (fun x : Fin (k+1) → ℝ => x j.castSucc) ⁻¹' Ici (-a) by
    ext x
    simp [firstPrefix]]
  exact ((measurable_pi_apply _ ) measurableSet_Iio).inter
    (MeasurableSet.iInter fun _ => (measurable_pi_apply _) measurableSet_Ici)

private def gridFirst (N : ℕ) (a : ℝ) (k : Fin (N+1)) : Set Ω :=
  gridSample B N k ⁻¹' firstPrefix a k

private def gridCross (N : ℕ) (a : ℝ) : Set Ω :=
  {ω | ∃ k : ℕ, k ≤ N ∧ B (gridTime N k) ω < -a}

private def terminalCross (a : ℝ) : Set Ω := B 1 ⁻¹' Iio (-a)

private def gridGood (N : ℕ) (d : ℝ) : Set Ω :=
  {ω | B 0 ω = 0 ∧ ∀ j : Fin N, |B (gridTime N (j.val+1)) ω - B (gridTime N j) ω| < d}

include hB in
omit hμ in
private lemma gridFirst_nullMeasurable (N : ℕ) (a : ℝ) (k : Fin (N+1)) :
    NullMeasurableSet (gridFirst B N a k) μ :=
  (gridSample_aemeasurable μ B hB N k).nullMeasurable (firstPrefix_measurable a k)

include hB in
omit hμ in
private lemma terminalCross_nullMeasurable (a : ℝ) :
    NullMeasurableSet (terminalCross B a) μ :=
  (hB.aemeasurable 1).nullMeasurable measurableSet_Iio

include hB in
omit hμ in
private lemma gridGood_nullMeasurable (N : ℕ) (d : ℝ) :
    NullMeasurableSet (gridGood B N d) μ := by
  rw [show gridGood B N d = B 0 ⁻¹' {0} ∩ ⋂ j : Fin N,
      (fun ω => |B (gridTime N (j.val+1)) ω - B (gridTime N j) ω|) ⁻¹' Iio d by
    ext ω
    simp [gridGood]]
  apply ((hB.aemeasurable 0).nullMeasurable (measurableSet_singleton _)).inter
  apply NullMeasurableSet.iInter
  intro j
  let f (ω : Ω) := B (gridTime N (j.val+1)) ω - B (gridTime N j) ω
  have hf : AEMeasurable f μ := (hB.aemeasurable _).sub (hB.aemeasurable _)
  exact (continuous_abs.measurable.comp_aemeasurable hf).nullMeasurable measurableSet_Iio

omit [MeasurableSpace Ω] in
private lemma gridFirst_cross (N : ℕ) (a : ℝ) (k : Fin (N+1)) {ω : Ω}
    (h : ω ∈ gridFirst B N a k) : B (gridTime N k) ω < -a :=
  h.1

omit [MeasurableSpace Ω] in
private lemma gridFirst_preceding (N : ℕ) (a : ℝ) (k : Fin (N+1)) {ω : Ω}
    (h : ω ∈ gridFirst B N a k) (j : ℕ) (hj : j < k) :
    -a ≤ B (gridTime N j) ω :=
  h.2 ⟨j,hj⟩

omit [MeasurableSpace Ω] in
private lemma iUnion_gridFirst (N : ℕ) (a : ℝ) :
    (⋃ k : Fin (N+1), gridFirst B N a k) = gridCross B N a := by
  classical
  ext ω
  constructor
  · intro h
    obtain ⟨k,hk⟩ := mem_iUnion.mp h
    exact ⟨k, Nat.le_of_lt_succ k.isLt, gridFirst_cross B N a k hk⟩
  · rintro ⟨k,hk,hω⟩
    have h : ∃ j : ℕ, B (gridTime N j) ω < -a := ⟨k,hω⟩
    let l : Fin (N+1) := ⟨Nat.find h, Nat.lt_succ_of_le ((Nat.find_min' h hω).trans hk)⟩
    refine mem_iUnion.mpr ⟨l, Nat.find_spec h, ?_⟩
    intro j
    exact le_of_not_gt (Nat.find_min h j.isLt)

omit [MeasurableSpace Ω] in
private lemma gridFirst_pairwise (N : ℕ) (a : ℝ) :
    Pairwise (fun k l : Fin (N+1) => Disjoint (gridFirst B N a k) (gridFirst B N a l)) := by
  intro k l hkl
  rw [Set.disjoint_left]
  intro ω hωk hωl
  rcases lt_or_gt_of_ne hkl with h | h
  · exact (not_lt_of_ge (gridFirst_preceding B N a l hωl k h))
      (gridFirst_cross B N a k hωk)
  · exact (not_lt_of_ge (gridFirst_preceding B N a k hωk l h))
      (gridFirst_cross B N a l hωl)

omit [MeasurableSpace Ω] in
private lemma terminalCross_subset_gridCross {N : ℕ} (hN : 0 < N) (a : ℝ) :
    terminalCross B a ⊆ gridCross B N a := by
  intro ω hω
  refine ⟨N, le_rfl, ?_⟩
  rwa [gridTime_last hN]

include hμ hB in
private lemma grid_reflection (N : ℕ) (hN : 0 < N) (k : Fin (N+1))
    (P : Set (Fin (k.val+1) → ℝ)) (hP : MeasurableSet P) (S : Set ℝ) (hS : MeasurableSet S) :
    μ {ω | gridSample B N k ω ∈ P ∧ B 1 ω ∈ S} =
      μ {ω | gridSample B N k ω ∈ P ∧ 2 * B (gridTime N k) ω - B 1 ω ∈ S} := by
  have h := finite_past_endpoint_reflection μ B hB k (fun j => gridTime N j)
    (fun _ _ h => gridTime_mono N h)
    (gridTime_last hN ▸ gridTime_mono N (Nat.le_of_lt_succ k.isLt))
  change μ.map (fun ω => (gridSample B N k ω, B 1 ω)) =
    μ.map (fun ω => (gridSample B N k ω, 2 * B (gridTime N k) ω - B 1 ω)) at h
  have hsample := gridSample_aemeasurable μ B hB N k
  have hterminal := hB.aemeasurable 1
  have hr : AEMeasurable (fun ω => 2 * B (gridTime N k) ω - B 1 ω) μ :=
    (aemeasurable_const.mul (hB.aemeasurable _)).sub hterminal
  have hEval := congrArg (fun ν : Measure ((Fin (k.val+1) → ℝ) × ℝ) => ν (P ×ˢ S)) h
  rw [Measure.map_apply_of_aemeasurable (hsample.prodMk hterminal) (hP.prod hS),
    Measure.map_apply_of_aemeasurable (hsample.prodMk hr) (hP.prod hS)] at hEval
  exact hEval

include hB in
omit hμ in
private lemma gridCross_inter_sum (N : ℕ) (a : ℝ) (E : Set Ω) (hE : NullMeasurableSet E μ) :
    μ (gridCross B N a ∩ E) = ∑ k : Fin (N+1), μ (gridFirst B N a k ∩ E) := by
  rw [← iUnion_gridFirst, iUnion_inter,
    measure_iUnion₀ (fun i j h => ((gridFirst_pairwise B N a h).mono
      Set.inter_subset_left Set.inter_subset_left).aedisjoint)
      (fun i => (gridFirst_nullMeasurable μ B hB N a i).inter hE), tsum_fintype]

private def endpointAtLeast (b : ℝ) : Set Ω := B 1 ⁻¹' Ici b

include hB in
omit hμ in
private lemma endpointAtLeast_nullMeasurable (b : ℝ) :
    NullMeasurableSet (endpointAtLeast B b) μ :=
  (hB.aemeasurable 1).nullMeasurable measurableSet_Ici

include hμ hB in
private lemma gridCross_endpoint_upper {N : ℕ} (hN : 0 < N) (a b : ℝ) (hb : -a ≤ b) :
    μ (gridCross B N a ∩ endpointAtLeast B b) ≤ μ (terminalCross B (2*a+b)) := by
  have hSub : terminalCross B (2*a+b) ⊆ gridCross B N a := by
    refine Set.Subset.trans (fun ω hω => ?_) (terminalCross_subset_gridCross B hN a)
    change B 1 ω < -(2*a+b) at hω
    change B 1 ω < -a
    linarith
  rw [gridCross_inter_sum μ B hB _ _ _ (endpointAtLeast_nullMeasurable μ B hB b)]
  conv_rhs => rw [← Set.inter_eq_right.mpr hSub,
    gridCross_inter_sum μ B hB _ _ _ (terminalCross_nullMeasurable μ B hB (2*a+b))]
  apply Finset.sum_le_sum
  intro k _
  change μ {ω | gridSample B N k ω ∈ firstPrefix a k ∧ B 1 ω ∈ Ici b} ≤ _
  rw [grid_reflection μ B hB N hN k (firstPrefix a k) (firstPrefix_measurable a k) _ measurableSet_Ici]
  apply measure_mono
  rintro ω ⟨hFirst,hEnd⟩
  refine ⟨hFirst, ?_⟩
  have hCross := gridFirst_cross B N a k hFirst
  change b ≤ 2 * B (gridTime N k) ω - B 1 ω at hEnd
  change B 1 ω < -(2*a+b)
  linarith

include hμ hB in
private lemma gridFirst_endpoint_lower {N : ℕ} (hN : 0 < N) (a : ℝ) (ha : 0 ≤ a)
    (b d : ℝ) (k : Fin (N+1)) :
    μ (gridFirst B N a k ∩ (terminalCross B (2*a+b+2*d) ∩ gridGood B N d)) ≤
      μ (gridFirst B N a k ∩ endpointAtLeast B b) := by
  let P : Set (Fin (k.val+1) → ℝ) :=
    firstPrefix a k ∩ (fun x => x (Fin.last k.val)) ⁻¹' Ici (-a-d)
  have hP : MeasurableSet P :=
    (firstPrefix_measurable a k).inter ((measurable_pi_apply _) measurableSet_Ici)
  calc
    _ ≤ μ {ω | gridSample B N k ω ∈ P ∧ B 1 ω ∈ Iio (-(2*a+b+2*d))} := by
      apply measure_mono
      rintro ω ⟨hk,hT,hG⟩
      refine ⟨⟨hk, ?_⟩,hT⟩
      change -a-d ≤ B (gridTime N k) ω
      have hPos : 0 < k.val := by
        by_contra! h
        have h0 : k.val = 0 := Nat.le_zero.mp h
        have hcross := gridFirst_cross B N a k hk
        rw [h0, gridTime_zero, hG.1] at hcross
        linarith
      have hPrev : k.val - 1 < k.val := Nat.sub_lt hPos (by norm_num)
      have hEq : k.val - 1 + 1 = k.val := Nat.sub_add_cancel hPos
      have hBefore := gridFirst_preceding B N a k hk (k.val-1) hPrev
      have hJump := hG.2 ⟨k.val-1, hPrev.trans_le (Nat.le_of_lt_succ k.isLt)⟩
      change |B (gridTime N (k.val-1+1)) ω - B (gridTime N (k.val-1)) ω| < d at hJump
      rw [hEq, abs_lt] at hJump
      linarith [hJump.1]
    _ = μ {ω | gridSample B N k ω ∈ P ∧
        2 * B (gridTime N k) ω - B 1 ω ∈ Iio (-(2*a+b+2*d))} :=
      grid_reflection μ B hB N hN k P hP _ measurableSet_Iio
    _ ≤ _ := by
      apply measure_mono
      rintro ω ⟨⟨hk,hbound⟩,hω⟩
      refine ⟨hk, ?_⟩
      change -a-d ≤ B (gridTime N k) ω at hbound
      change 2 * B (gridTime N k) ω - B 1 ω < -(2*a+b+2*d) at hω
      change b ≤ B 1 ω
      linarith

include hμ hB in
private lemma gridCross_endpoint_lower {N : ℕ} (hN : 0 < N) (a : ℝ) (ha : 0 ≤ a)
    (b : ℝ) (hb : -a ≤ b) (d : ℝ) (hd : 0 < d) :
    μ (terminalCross B (2*a+b+2*d)) ≤
      μ (gridCross B N a ∩ endpointAtLeast B b) + μ (gridGood B N d)ᶜ := by
  let T := terminalCross B (2*a+b+2*d)
  let G := gridGood B N d
  have hT : T ⊆ gridCross B N a := by
    refine Set.Subset.trans (fun ω hω => ?_) (terminalCross_subset_gridCross B hN a)
    change B 1 ω < -(2*a+b+2*d) at hω
    change B 1 ω < -a
    linarith
  have hG : NullMeasurableSet G μ := gridGood_nullMeasurable μ B hB N d
  have hTG : NullMeasurableSet (T ∩ G) μ :=
    (terminalCross_nullMeasurable μ B hB (2*a+b+2*d)).inter hG
  have hGood : μ (T ∩ G) ≤ μ (gridCross B N a ∩ endpointAtLeast B b) := by
    rw [← Set.inter_eq_right.mpr (Set.inter_subset_left.trans hT),
      gridCross_inter_sum μ B hB _ _ _ hTG,
      gridCross_inter_sum μ B hB _ _ _ (endpointAtLeast_nullMeasurable μ B hB b)]
    exact Finset.sum_le_sum fun k _ => gridFirst_endpoint_lower μ B hB hN a ha b d k
  rw [← measure_inter_add_sdiff₀ T hG]
  exact add_le_add hGood (measure_mono (Set.sdiff_subset_compl T G))

private def dyadicSize (n : ℕ) : ℕ := 2^n

private lemma dyadicSize_pos (n : ℕ) : 0 < dyadicSize n := by
  exact pow_pos (by decide) _

private lemma gridTime_adjacent {N : ℕ} (hN : 0 < N) (j : ℕ) :
    dist (gridTime N (j+1)) (gridTime N j) = (1 : ℝ)/N := by
  have h : 0 < (N : ℝ) := by exact_mod_cast hN
  rw [NNReal.dist_eq, abs_of_nonneg (sub_nonneg.mpr (by
    exact_mod_cast gridTime_mono N (Nat.le_succ j)))]
  push_cast [gridTime]
  field_simp
  ring

private lemma dyadicMesh_tendsto :
    Tendsto (fun n : ℕ => (1 : ℝ) / dyadicSize n) atTop (𝓝 0) := by
  have h := tendsto_pow_atTop_nhds_zero_of_lt_one
    (show 0 ≤ (1/2 : ℝ) by norm_num) (by norm_num : (1/2 : ℝ) < 1)
  simpa only [dyadicSize, Nat.cast_pow, Nat.cast_ofNat, one_div_pow] using h

include hB in
omit hμ in
private lemma gridGood_dyadic_ae_eventually (d : ℝ) (hd : 0 < d) :
    ∀ᵐ ω ∂μ, ∀ᶠ n in atTop, ω ∈ gridGood B (dyadicSize n) d := by
  filter_upwards [hB.cont, hB.eval_zero_ae_eq_zero] with ω hcont hzero
  have hUC := isCompact_Icc.uniformContinuousOn_of_continuous
    (s := Icc (0 : ℝ≥0) 1) hcont.continuousOn
  obtain ⟨δ, hδ, hclose⟩ := Metric.uniformContinuousOn_iff.mp hUC d hd
  filter_upwards [dyadicMesh_tendsto.eventually_lt_const hδ] with n hn
  refine ⟨hzero, ?_⟩
  intro j
  have h₀ : gridTime (dyadicSize n) (j.val+1) ∈ Icc (0 : ℝ≥0) 1 := by
    refine ⟨zero_le, ?_⟩
    rw [← gridTime_last (dyadicSize_pos n)]
    exact gridTime_mono _ (Nat.succ_le_of_lt j.isLt)
  have h₁ : gridTime (dyadicSize n) j.val ∈ Icc (0 : ℝ≥0) 1 :=
    ⟨zero_le, (gridTime_mono _ (Nat.le_succ _)).trans h₀.2⟩
  simpa only [Real.dist_eq] using hclose _ h₀ _ h₁
    (gridTime_adjacent (dyadicSize_pos n) j.val ▸ hn)

include hB in
private lemma gridGood_dyadic_compl_tendsto (d : ℝ) (hd : 0 < d) :
    Tendsto (fun n => μ (gridGood B (dyadicSize n) d)ᶜ) atTop (𝓝 0) := by
  let F (n : ℕ) : Set Ω := ⋃ (k : ℕ) (_ : n ≤ k), (gridGood B (dyadicSize k) d)ᶜ
  have hF : Antitone F := by
    intro i j hij
    refine iUnion_subset fun k => iUnion_subset fun hjk => ?_
    exact subset_iUnion_of_subset k (subset_iUnion_of_subset (hij.trans hjk) subset_rfl)
  have hmF : ∀ n, NullMeasurableSet (F n) μ := fun n =>
    NullMeasurableSet.iUnion fun k => NullMeasurableSet.iUnion fun _ =>
      (gridGood_nullMeasurable μ B hB (dyadicSize k) d).compl
  have hae : ∀ᵐ ω ∂μ, ω ∉ ⋂ n, F n := by
    filter_upwards [gridGood_dyadic_ae_eventually μ B hB d hd] with ω hω
    obtain ⟨n, hn⟩ := eventually_atTop.1 hω
    intro h
    obtain ⟨k, hnk⟩ := mem_iUnion.mp (mem_iInter.mp h n)
    obtain ⟨hkn, hk⟩ := mem_iUnion.mp hnk
    exact hk (hn k hkn)
  have hNull : μ (⋂ n, F n) = 0 := by
    simpa only [ae_iff, not_not, Set.ofPred_mem_eq] using hae
  have hlim := tendsto_measure_iInter_atTop (μ := μ) hmF hF ⟨0, measure_ne_top _ _⟩
  rw [hNull] at hlim
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
  · exact fun _ => zero_le
  · intro n
    exact measure_mono (subset_iUnion_of_subset n (subset_iUnion_of_subset le_rfl subset_rfl))

omit [MeasurableSpace Ω] in
private lemma dyadic_gridCross_step (a : ℝ) (n : ℕ) :
    gridCross B (dyadicSize n) a ⊆ gridCross B (dyadicSize (n+1)) a := by
  rintro ω ⟨j, hj, hω⟩
  have hSize : dyadicSize (n+1) = dyadicSize n * 2 := pow_succ _ _
  refine ⟨j*2, hSize ▸ Nat.mul_le_mul_right 2 hj, ?_⟩
  rwa [show gridTime (dyadicSize (n+1)) (j*2) = gridTime (dyadicSize n) j by
    rw [gridTime, gridTime, hSize, Nat.cast_mul, Nat.cast_mul, mul_div_mul_right]
    norm_num]

private def pathCross (B : ℝ≥0 → Ω → ℝ) (a : ℝ) : Set Ω :=
  {ω | ∃ t : ℝ≥0, t ≤ 1 ∧ B t ω < -a}

omit [MeasurableSpace Ω] in
private lemma gridCross_subset_pathCross {N : ℕ} (hN : 0 < N) (a : ℝ) :
    gridCross B N a ⊆ pathCross B a := by
  rintro ω ⟨j, hj, hω⟩
  refine ⟨gridTime N j, ?_, hω⟩
  rw [← gridTime_last hN]
  exact gridTime_mono N hj

private lemma dyadic_grid_approximates (t : ℝ≥0) (ht : t ≤ 1) :
    ∃ j : ℕ → ℕ, (∀ n, j n ≤ dyadicSize n) ∧
      Tendsto (fun n => gridTime (dyadicSize n) (j n)) atTop (𝓝 t) := by
  let j (n : ℕ) := ⌊(t : ℝ)*(dyadicSize n : ℝ)⌋₊
  refine ⟨j, ?_, ?_⟩
  · intro n
    apply Nat.floor_le_of_le
    have h : (t : ℝ) ≤ 1 := by exact_mod_cast ht
    simpa only [one_mul] using
      (mul_le_mul_of_nonneg_right h (Nat.cast_nonneg (dyadicSize n)))
  · apply Metric.tendsto_atTop.2
    intro ε hε
    obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 (dyadicMesh_tendsto.eventually_lt_const hε)
    refine ⟨n₀, fun n hn => ?_⟩
    have hpos : (0 : ℝ) < dyadicSize n := by exact_mod_cast dyadicSize_pos n
    have hj : (j n : ℝ) ≤ (t : ℝ)*dyadicSize n :=
      Nat.floor_le (mul_nonneg t.property hpos.le)
    have hj' : (t : ℝ)*dyadicSize n < (j n : ℝ)+1 := Nat.lt_floor_add_one _
    rw [NNReal.dist_eq]
    change |(j n : ℝ) / dyadicSize n - (t : ℝ)| < ε
    rw [abs_of_nonpos (sub_nonpos.mpr ((div_le_iff₀ hpos).mpr hj))]
    have hmesh : (1 : ℝ) / dyadicSize n < ε := hn₀ n hn
    apply lt_trans _ hmesh
    rw [neg_sub, sub_div' hpos.ne']
    exact (div_lt_div_iff_of_pos_right hpos).mpr (by linarith)

include hB in
omit hμ in
private lemma pathCross_ae_iUnion_gridCross (a : ℝ) :
    pathCross B a =ᵐ[μ] ⋃ n, gridCross B (dyadicSize n) a := by
  filter_upwards [hB.cont] with ω hcont
  apply propext
  constructor
  · rintro ⟨t, ht, hω⟩
    obtain ⟨j, hj, hlim⟩ := dyadic_grid_approximates t ht
    have h := (hcont.continuousAt.tendsto.comp hlim).eventually_lt_const hω
    obtain ⟨m, hm⟩ := eventually_atTop.1 h
    exact mem_iUnion.mpr ⟨m, j m, hj m, hm m le_rfl⟩
  · intro h
    obtain ⟨n, hn⟩ := mem_iUnion.mp h
    exact gridCross_subset_pathCross B (dyadicSize_pos n) a hn

include hB in
omit hμ in
private lemma pathCross_nullMeasurable (a : ℝ) : NullMeasurableSet (pathCross B a) μ := by
  apply NullMeasurableSet.congr _ (pathCross_ae_iUnion_gridCross μ B hB a).symm
  apply NullMeasurableSet.iUnion
  intro n
  rw [← iUnion_gridFirst]
  exact NullMeasurableSet.iUnion (gridFirst_nullMeasurable μ B hB _ _)

include hμ hB in
private lemma pathCross_endpoint_measure (a b : ℝ) (ha : 0 ≤ a) (hb : -a ≤ b) :
    μ (pathCross B a ∩ endpointAtLeast B b) = μ (terminalCross B (2*a+b)) := by
  let E := endpointAtLeast B b
  have hMon : Monotone (fun n => gridCross B (dyadicSize n) a ∩ E) :=
    fun _ _ h => Set.inter_subset_inter_left E ((monotone_nat_of_le_succ (dyadic_gridCross_step B a)) h)
  have hlim := tendsto_measure_iUnion_atTop (μ := μ) hMon
  have hEq : pathCross B a ∩ E =ᵐ[μ] ⋃ n, gridCross B (dyadicSize n) a ∩ E := by
    rw [← iUnion_inter]
    filter_upwards [pathCross_ae_iUnion_gridCross μ B hB a] with ω hω
    change (ω ∈ pathCross B a) = (ω ∈ ⋃ n, gridCross B (dyadicSize n) a) at hω
    exact and_congr_left_eq (fun _ => hω)
  rw [← measure_congr hEq] at hlim
  apply le_antisymm
  · exact le_of_tendsto' hlim (fun n => gridCross_endpoint_upper μ B hB (dyadicSize_pos n) a b hb)
  · let d (n : ℕ) : ℝ := 1/(n+1)
    have hd (n) : 0 < d n := by dsimp [d]; positivity
    have hdt : Tendsto d atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    have hL (n : ℕ) : μ (terminalCross B (2*a+b+2*d n)) ≤ μ (pathCross B a ∩ E) := by
      have h₁ : Tendsto (fun m => μ (pathCross B a ∩ E) + μ (gridGood B (dyadicSize m) (d n))ᶜ)
          atTop (𝓝 (μ (pathCross B a ∩ E))) := by
        have hConst : Tendsto (fun _ : ℕ => μ (pathCross B a ∩ E)) atTop
            (𝓝 (μ (pathCross B a ∩ E))) := tendsto_const_nhds
        simpa only [add_zero] using hConst.add (gridGood_dyadic_compl_tendsto μ B hB _ (hd n))
      apply ge_of_tendsto' h₁
      intro m
      exact (gridCross_endpoint_lower μ B hB (dyadicSize_pos m) a ha b hb _ (hd n)).trans
        (add_le_add_left (measure_mono (Set.inter_subset_inter_left E
          (gridCross_subset_pathCross B (dyadicSize_pos m) a))) _)
    have hUnion : (⋃ n, terminalCross B (2*a+b+2*d n)) = terminalCross B (2*a+b) := by
      ext ω
      simp only [mem_iUnion]
      constructor
      · rintro ⟨n, hn⟩
        change B 1 ω < -(2*a+b+2*d n) at hn
        change B 1 ω < -(2*a+b)
        linarith [hd n]
      · intro hω
        change B 1 ω < -(2*a+b) at hω
        have ht : Tendsto (fun n => -(2*a+b+2*d n)) atTop (𝓝 (-(2*a+b))) := by
          simpa only [mul_zero, add_zero] using (tendsto_const_nhds.add (hdt.const_mul 2)).neg
        obtain ⟨n, hn⟩ := (ht.eventually_const_lt hω).exists
        exact ⟨n, hn⟩
    have hMono : Monotone (fun n => terminalCross B (2*a+b+2*d n)) := by
      intro n m hnm ω hω
      change B 1 ω < -(2*a+b+2*d n) at hω
      change B 1 ω < -(2*a+b+2*d m)
      have h : d m ≤ d n := by
        dsimp [d]
        exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hnm)
      linarith
    have hT := tendsto_measure_iUnion_atTop (μ := μ) hMono
    rw [hUnion] at hT
    exact le_of_tendsto' hT hL

include hμ hB in
private lemma pathCross_measure (a : ℝ) (ha : 0 ≤ a) :
    μ (pathCross B a) = μ (terminalCross B a) + μ (terminalCross B a) := by
  have hSub := (terminalCross_subset_gridCross B (N := 1) (by decide) a).trans
    (gridCross_subset_pathCross B (N := 1) (by decide) a)
  have hSplit := measure_inter_add_sdiff₀ (pathCross B a) (terminalCross_nullMeasurable μ B hB a)
  rw [Set.inter_eq_right.mpr hSub] at hSplit
  rw [← hSplit]
  congr 1
  have hSet : pathCross B a \ terminalCross B a = pathCross B a ∩ endpointAtLeast B (-a) := by
    ext ω
    simp [terminalCross, endpointAtLeast, not_lt]
  rw [hSet, pathCross_endpoint_measure μ B hB a (-a) ha le_rfl]
  rw [show 2*a+-a = a by ring]

private lemma standardGaussian_tail_symmetry (a : ℝ) :
    (gaussianReal 0 1).real (Iio (-a)) = (gaussianReal 0 1).real (Ioi a) := by
  have h := congrArg (fun ν : Measure ℝ => ν.real (Ioi a))
    (gaussianReal_map_neg (μ := 0) (v := 1))
  have hpre : (fun x : ℝ => -x) ⁻¹' Ioi a = Iio (-a) := by
    ext x
    simp only [mem_preimage, mem_Ioi, mem_Iio]
    constructor <;> intro h <;> linarith
  simpa only [neg_zero, Measure.real, Measure.map_apply measurable_neg measurableSet_Ioi, hpre] using h

private lemma standardGaussian_half :
    (gaussianReal 0 1).real (Iic 0) = 1/2 := by
  let : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal (by norm_num)
  have hAtom : (gaussianReal 0 1).real {0} = 0 := by simp [Measure.real]
  have he := measureReal_sdiff_null (μ := gaussianReal 0 1) (s₁ := Iic 0) hAtom
  rw [show Iic (0 : ℝ) \ {0} = Iio 0 by ext x; simp] at he
  have hsym := standardGaussian_tail_symmetry 0
  rw [neg_zero, he] at hsym
  have h := probReal_compl_eq_one_sub (μ := gaussianReal 0 1)
    (measurableSet_Ioi : MeasurableSet (Ioi (0 : ℝ)))
  rw [compl_Ioi] at h
  linarith

private lemma standardGaussian_oneSided_bound (a : ℝ) (ha : 0 ≤ a) :
    2 * (gaussianReal 0 1).real (Iic a) - 1 ≤ Real.sqrt (2/Real.pi) * a := by
  let c : ℝ := (Real.sqrt (2*Real.pi))⁻¹
  have hc : 0 ≤ c := inv_nonneg.mpr (Real.sqrt_nonneg _)
  have hPDF (x : ℝ) : gaussianPDFReal 0 1 x ≤ c := by
    have he : Real.exp (-x^2/2) ≤ 1 :=
      Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg x)) (by norm_num))
    simpa only [gaussianPDFReal_def, NNReal.coe_one, mul_one, sub_zero, c] using
      mul_le_mul_of_nonneg_left he hc
  have hDensity : (gaussianReal 0 1).real (Ioc 0 a) ≤ c*a := by
    rw [Measure.real, gaussianReal_apply_eq_integral 0 (by norm_num : (1 : ℝ≥0) ≠ 0),
      ENNReal.toReal_ofReal (integral_nonneg_of_ae (ae_of_all _ (gaussianPDFReal_nonneg _ _)))]
    calc
      _ ≤ ∫ x in Ioc (0 : ℝ) a, c :=
        setIntegral_mono_on (integrable_gaussianPDFReal 0 1).integrableOn
          (integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top))
          measurableSet_Ioc (fun x _ => hPDF x)
      _ = c*a := by
        rw [integral_const, Measure.real, Measure.restrict_apply_univ, Real.volume_Ioc,
          sub_zero, ENNReal.toReal_ofReal ha, smul_eq_mul, mul_comm]
  have hSplit := measureReal_inter_add_sdiff (μ := gaussianReal 0 1) (s := Iic a)
    (measurableSet_Iic : MeasurableSet (Iic (0 : ℝ)))
  rw [Set.inter_eq_right.mpr (Iic_subset_Iic.mpr ha),
    show Iic a \ Iic 0 = Ioc 0 a by ext x; simp [and_comm], standardGaussian_half] at hSplit
  have hScale : 2*c = Real.sqrt (2/Real.pi) := by
    dsimp only [c]
    rw [Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    have hπ := (Real.sqrt_pos.2 Real.pi_pos).ne'
    have h₂ := (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 2)).ne'
    field_simp [hπ, h₂]
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  rw [← hSplit, ← hScale, mul_assoc]
  linarith

include hμ hB in
/-- The exact unit-time one-sided reflection law and its Gaussian density bound. -/
theorem minimum_reflection (a : ℝ) (ha : 0 ≤ a) :
    μ.real {ω | ∀ t : ℝ≥0, t ≤ 1 → -a ≤ B t ω} =
        2 * (gaussianReal 0 1).real (Iic a) - 1 ∧
    μ.real {ω | ∀ t : ℝ≥0, t ≤ 1 → -a ≤ B t ω} ≤ Real.sqrt (2 / Real.pi) * a := by
  have hP : {ω | ∀ t : ℝ≥0, t ≤ 1 → -a ≤ B t ω} = (pathCross B a)ᶜ := by
    ext ω
    simp [pathCross, not_lt]
  have hT : μ.real (terminalCross B a) = (gaussianReal 0 1).real (Ioi a) := by
    rw [← standardGaussian_tail_symmetry a]
    unfold terminalCross Measure.real
    rw [← Measure.map_apply_of_aemeasurable (hB.aemeasurable 1) measurableSet_Iio,
      (hB.toIsPreBrownianReal.hasLaw_eval 1).map_eq]
  have hCross : μ.real (pathCross B a) = 2*μ.real (terminalCross B a) := by
    rw [Measure.real, pathCross_measure μ B hB a ha,
      ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _), two_mul]
    rfl
  rw [hP, probReal_compl_eq_one_sub₀ (pathCross_nullMeasurable μ B hB a), hCross, hT,
    show Ioi a = (Iic a)ᶜ by simp, probReal_compl_eq_one_sub measurableSet_Iic]
  constructor
  · ring
  · linarith [standardGaussian_oneSided_bound a ha]

omit [MeasurableSpace Ω] in
private lemma scaled_pathCross_eq (T : ℝ≥0) (hT : 0 < T) (a : ℝ) :
    pathCross (fun t ω => (Real.sqrt (T : ℝ))⁻¹ * B (T*t) ω) (a / Real.sqrt (T : ℝ)) =
      {ω | ∃ t : ℝ≥0, t ≤ T ∧ B t ω < -a} := by
  have hs : 0 < Real.sqrt (T : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hT)
  ext ω
  simp only [pathCross, mem_ofPred_eq, inv_mul_eq_div, ← neg_div, div_lt_div_iff_of_pos_right hs]
  constructor
  · rintro ⟨t, ht, h⟩
    exact ⟨T*t, by simpa only [mul_one] using mul_le_mul_right ht T, h⟩
  · rintro ⟨t, ht, h⟩
    have ht' : t/T ≤ 1 := (div_le_iff₀ hT).2 (by simpa only [one_mul] using ht)
    have he : T * (t/T) = t := by rw [mul_comm, div_mul_cancel₀ _ hT.ne']
    exact ⟨t/T, ht', he.symm ▸ h⟩

include hμ hB in
/-- Reflection at level `-a`, jointly with the terminal cutoff `b` above
that level. The same Brownian path is used for the crossing and endpoint. -/
theorem minimum_endpoint_reflection (T : ℝ≥0) (hT : 0 < T)
    (a b : ℝ) (ha : 0 ≤ a) (hb : -a ≤ b) :
    μ {ω | (∃ t : ℝ≥0, t ≤ T ∧ B t ω < -a) ∧ b ≤ B T ω} =
      μ {ω | B T ω < -(2*a+b)} := by
  let s := Real.sqrt (T : ℝ)
  have hs : 0 < s := Real.sqrt_pos.2 (by exact_mod_cast hT)
  let C (t : ℝ≥0) (ω : Ω) := s⁻¹ * B (T*t) ω
  have hC : IsBrownianReal C μ := hB.smul hT.ne'
  have hCut : -(a/s) ≤ b/s := by
    rw [← neg_div]
    exact div_le_div_of_nonneg_right hb hs.le
  have h := pathCross_endpoint_measure μ C hC (a/s) (b/s) (div_nonneg ha hs.le) hCut
  have hCross : pathCross C (a/s) = {ω | ∃ t : ℝ≥0, t ≤ T ∧ B t ω < -a} :=
    scaled_pathCross_eq B T hT a
  have hEnd : endpointAtLeast C (b/s) = {ω | b ≤ B T ω} := by
    ext ω
    change b/s ≤ s⁻¹ * B (T*1) ω ↔ b ≤ B T ω
    rw [mul_one, inv_mul_eq_div, div_le_div_iff_of_pos_right hs]
  have hRef : terminalCross C (2*(a/s)+b/s) = {ω | B T ω < -(2*a+b)} := by
    ext ω
    change s⁻¹ * B (T*1) ω < -(2*(a/s)+b/s) ↔ B T ω < -(2*a+b)
    rw [mul_one, inv_mul_eq_div, show 2*(a/s)+b/s = (2*a+b)/s by ring,
      ← neg_div, div_lt_div_iff_of_pos_right hs]
  rwa [hCross, hEnd, hRef] at h

include hμ hB in
/-- The surviving endpoint tail of Brownian motion killed at the lower
barrier. This is the difference of the two reflected terminal tails. -/
theorem minimum_survival_endpoint (T : ℝ≥0) (hT : 0 < T)
    (a b : ℝ) (ha : 0 ≤ a) (hb : -a ≤ b) :
    μ {ω | (∀ t : ℝ≥0, t ≤ T → -a ≤ B t ω) ∧ b ≤ B T ω} =
      μ {ω | b ≤ B T ω} - μ {ω | B T ω < -(2*a+b)} := by
  let E : Set Ω := {ω | b ≤ B T ω}
  let C : Set Ω := {ω | ∃ t : ℝ≥0, t ≤ T ∧ B t ω < -a}
  have hC : NullMeasurableSet C μ := by
    change NullMeasurableSet {ω | ∃ t : ℝ≥0, t ≤ T ∧ B t ω < -a} μ
    rw [← scaled_pathCross_eq B T hT a]
    exact pathCross_nullMeasurable μ _ (hB.smul hT.ne') _
  have hCross := minimum_endpoint_reflection μ B hB T hT a b ha hb
  change μ (C ∩ E) = _ at hCross
  have hS : {ω | (∀ t : ℝ≥0, t ≤ T → -a ≤ B t ω) ∧ b ≤ B T ω} = E \ C := by
    ext ω
    simp [E, C, not_lt, and_comm]
  have hAdd := measure_inter_add_sdiff₀ E hC
  rw [inter_comm E C, hCross] at hAdd
  rw [hS, ← hAdd, ENNReal.add_sub_cancel_left (measure_ne_top _ _)]

include hμ hB in
/-- The two exact Gaussian tails for a Brownian motion started at `x`
and killed at the lower barrier. The formula is stated on the same path
and for every positive duration, including a terminal cutoff at the barrier. -/
theorem killed_endpoint_gaussian_tails (T : ℝ≥0) (hT : 0 < T)
    (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    μ {ω | (∀ t : ℝ≥0, t ≤ T → 0 ≤ x + B t ω) ∧ y ≤ x + B T ω} =
      gaussianReal x T (Ici y) - gaussianReal (-x) T (Ici y) := by
  have hB₀ := hB.toIsPreBrownianReal.hasLaw_eval T
  have hPlus : HasLaw (fun ω => x + B T ω) (gaussianReal x T) μ := by
    simpa only [zero_add] using gaussianReal_const_add hB₀ x
  have hMinus : HasLaw (fun ω => -x + -B T ω) (gaussianReal (-x) T) μ := by
    simpa only [neg_zero, zero_add, Pi.neg_apply] using gaussianReal_const_add (gaussianReal_neg hB₀) (-x)
  have hS : {ω | (∀ t : ℝ≥0, t ≤ T → 0 ≤ x + B t ω) ∧ y ≤ x + B T ω} =
      {ω | (∀ t : ℝ≥0, t ≤ T → -x ≤ B t ω) ∧ y-x ≤ B T ω} := by
    ext ω
    constructor
    · rintro ⟨h₁,h₂⟩
      exact ⟨fun t ht => by linarith only [h₁ t ht], by linarith only [h₂]⟩
    · rintro ⟨h₁,h₂⟩
      exact ⟨fun t ht => by linarith only [h₁ t ht], by linarith only [h₂]⟩
  have hP : μ {ω | y-x ≤ B T ω} = gaussianReal x T (Ici y) := by
    have hEq : {ω | y-x ≤ B T ω} = (fun ω => x + B T ω) ⁻¹' Ici y := by
      ext ω
      change y-x ≤ B T ω ↔ y ≤ x + B T ω
      constructor <;> intro h <;> linarith only [h]
    rw [hEq, ← Measure.map_apply_of_aemeasurable hPlus.aemeasurable measurableSet_Ici, hPlus.map_eq]
  have hM : μ {ω | B T ω < -(2*x+(y-x))} = gaussianReal (-x) T (Ici y) := by
    have hEq : {ω | B T ω < -(2*x+(y-x))} = (fun ω => -x + -B T ω) ⁻¹' Ioi y := by
      ext ω
      change B T ω < -(2*x+(y-x)) ↔ y < -x + -B T ω
      constructor <;> intro h <;> linarith only [h]
    let _ : NullSingletonClass (gaussianReal (-x) T) := nullSingletonClass_gaussianReal hT.ne'
    rw [hEq, ← Measure.map_apply_of_aemeasurable hMinus.aemeasurable measurableSet_Ioi,
      hMinus.map_eq, measure_congr Ioi_ae_eq_Ici]
  rw [hS, minimum_survival_endpoint μ B hB T hT x (y-x) hx (by linarith), hP, hM]

end WP.Probability.BrownianReflection
