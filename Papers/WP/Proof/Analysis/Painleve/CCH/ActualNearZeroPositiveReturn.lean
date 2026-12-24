import Papers.WP.Proof.Analysis.Painleve.CCH.NearZeroCenteredReturnVolterra

/-! Ordinary continuation of the constructed near-zero positive seven-piece return. -/
noncomputable section
namespace WP.Analysis.PainleveNearZeroReturn
open Complex Set Filter Metric MeasureTheory
open PainleveCompactReturn PainlevePositivePrefix PainlevePositiveSuffix PainleveCriticalSegment
open PainleveNativeElliptic PainleveNote9FullDomain PainleveOriginalContour
open PainleveBorel PainleveNativeEnergy PainleveNativeActual
open PainleveNativeLowerContour PainleveNativeNote9Graph
open scoped Topology

lemma nearZeroWeight_endpoint_lower {s : ℂ} (hs : 0 < ‖s‖) (i : Fin 7) {b : ℝ}
    (hb : b = 0 ∨ b = 1) : 1 / 3 ≤ nearZeroWeight i s b := by
  by_cases hi : i = 3
  · subst i
    change 1 / 3 ≤ criticalWeight ‖s‖ b
    have hw := criticalWeight_pos (t := b) hs
    have hsq := criticalWeight_sq (t := b) hs
    rw [criticalCoordinate_norm_sq] at hsq
    rcases hb with rfl | rfl <;> norm_num [criticalA] at hsq <;> nlinarith
  · simp only [nearZeroWeight, ite_eq_right hi]
    norm_num

lemma NearZeroVolterraData.root_base {s x : ℂ} {hs : NearZeroInitial nearZeroRadius s x}
    (q : NearZeroVolterraData s x hs) : q.root 0 ⟨0, by norm_num⟩ = positivePieceRoot 0 s 0 := by
  change nearZeroMovingRoot 0 s x 0 (q.correction 0 ⟨0, by norm_num⟩) = _
  rw [q.correction_base]
  norm_num [nearZeroMovingRoot, nearZeroReferenceRoot, nearZeroReferenceParameter,
    nearZeroPredictor, positivePartialJ_base, prefixAnchoredRoot_zero]

lemma nearZero_next_cast (i : Fin 6) : positiveNextIndex i.castSucc = i.succ := by
  fin_cases i <;> rfl

set_option maxHeartbeats 800000 in
-- The two mixed-anchor joins are determined by their common actual cubic and root neighborhood.
lemma NearZeroVolterraData.root_join {s x : ℂ} {hs : NearZeroInitial nearZeroRadius s x}
    (q : NearZeroVolterraData s x hs) (hx : 1000000000000 ≤ ‖x‖) (i : Fin 6) :
    q.root i.castSucc ⟨1, by norm_num⟩ = q.root i.succ ⟨0, by norm_num⟩ := by
  have hxpos : 0 < ‖x‖ := by linarith
  have hsq : q.root i.castSucc ⟨1, by norm_num⟩ ^ 2 =
      q.root i.succ ⟨0, by norm_num⟩ ^ 2 := by
    rw [q.root_square, q.root_square, positivePieceCoordinate_join, nearZero_next_cast,
      q.energy_join]
  let r := positivePieceRoot i.castSucc s 1
  have h₁ := nearZero_root_static_deviation hs q.correction q.factor_control
    q.correction_small i.castSucc ⟨1, by norm_num⟩
  have h₂ := nearZero_root_static_deviation hs q.correction q.factor_control
    q.correction_small i.succ ⟨0, by norm_num⟩
  have hw₁ := nearZeroWeight_endpoint_lower hs.1 i.castSucc (Or.inr rfl)
  have hw₂ := nearZeroWeight_endpoint_lower hs.1 i.succ (Or.inl rfl)
  have hnorm := (nearZero_static_root_bounds hs i.castSucc (t := 1) (by norm_num)).1
  have hlo : 1 / 120 ≤ ‖r‖ := by dsimp only [r]; linarith
  have hsmall (w : ℝ) (hw : 1 / 3 ≤ w) : 960100 / (‖x‖ * w) < 1 / 1000 := by
    apply (div_lt_iff₀ (mul_pos hxpos (by linarith))).mpr
    nlinarith [mul_le_mul_of_nonneg_left hw hxpos.le]
  have hb₁ : ‖q.root i.castSucc ⟨1, by norm_num⟩ - r‖ < 1 / 1000 :=
    h₁.trans_lt (hsmall _ hw₁)
  have hb₂ : ‖q.root i.succ ⟨0, by norm_num⟩ - r‖ < 1 / 1000 := by
    dsimp only [r]
    rw [positivePieceRoot_join i.castSucc hs.fullDomain, nearZero_next_cast]
    exact h₂.trans_lt (hsmall _ hw₂)
  exact equal_of_square_of_close_reference (r := r) hsq (by linarith)

lemma NearZeroVolterraData.position_im_neg {s x : ℂ} {hs : NearZeroInitial nearZeroRadius s x}
    (q : NearZeroVolterraData s x hs) (i : Fin 7) (t : PrefixTime) : (q.position i t).im < 0 := by
  have hr : 0 < ‖x‖ := lt_of_lt_of_le (by norm_num) hs.2.2.2.1
  have hIm := hs.2.2.2.2.1
  have hRe := hs.2.2.2.2.2.1
  have hn := Complex.norm_le_abs_re_add_abs_im x
  rw [abs_of_neg hIm] at hn
  have hd := (le_abs_self (q.position i t - x).im).trans (Complex.abs_im_le_norm _)
  have hdisp := nearZeroPositionFamily_point_bound hs q.correction q.factor_control i t
  change ‖q.position i t - x‖ ≤ _ at hdisp
  have hp := q.position_quarter
  simp only [Complex.sub_im] at hd
  linarith

lemma nearZeroWeight_uniform_lower {s : ℂ} (_hs : 0 < ‖s‖) (i : Fin 7) (t : ℝ) :
    min 1 (Real.sqrt ‖s‖) ≤ nearZeroWeight i s t := by
  by_cases hi : i = 3
  · subst i
    apply (min_le_right _ _).trans
    change Real.sqrt ‖s‖ ≤ Real.sqrt (‖criticalCoordinate t‖ ^ 2 + ‖s‖)
    apply Real.sqrt_le_sqrt
    nlinarith [sq_nonneg ‖criticalCoordinate t‖]
  · simpa only [nearZeroWeight, ite_eq_right hi] using min_le_left (1 : ℝ) (Real.sqrt ‖s‖)

set_option maxHeartbeats 800000 in
-- Differentiability is on the entire closed piece, including both joining endpoints.
lemma NearZeroVolterraData.root_differentiableWithinAt {s x : ℂ}
    {hs : NearZeroInitial nearZeroRadius s x} (q : NearZeroVolterraData s x hs)
    (i : Fin 7) (t : PrefixTime) :
    DifferentiableWithinAt ℝ (nearZeroRealCurve q.root i) (Icc (0 : ℝ) 1) t := by
  let r := nearZeroReferenceRoot i s x
  have hr : DifferentiableWithinAt ℝ r (Icc (0 : ℝ) 1) t :=
    (positiveRoot_time_differentiable i (nearZeroReferenceParameter_mem hs i)
      t.property).differentiableWithinAt
  have hrn : r t ≠ 0 := nearZero_reference_root_ne_zero hs i t.property
  let Q := fun u : ℝ =>
    (nearZeroRealCurve q.energy i u - nearZeroReferenceParameter i s x) / r u ^ 2
  have hQ : DifferentiableWithinAt ℝ (fun u => 1 + Q u) (Icc (0 : ℝ) 1) t :=
    (differentiableWithinAt_const (1 : ℂ)).add
      (((q.energy_hasDerivWithinAt i t).differentiableWithinAt.sub
        (differentiableWithinAt_const _)).div (hr.pow 2) (pow_ne_zero 2 hrn))
  have heQ : Q t = (nearZeroPredictor i s x t - nearZeroReferenceParameter i s x +
      q.correction i t) / nearZeroReferenceRoot i s x t ^ 2 := by
    dsimp only [Q, r]
    rw [nearZeroRealCurve_at _ _ t.property, q.energy_apply]
    congr 1
    ring
  have hqn := (q.factor_control i t).trans nearZeroFactorRadius_small
  rw [← heQ] at hqn
  have hRe := (abs_le.mp (Complex.abs_re_le_norm (Q t))).1
  have hCut : 0 < (1 + Q t).re := by simp only [Complex.add_re, Complex.one_re]; linarith
  have hsqrt := ((Complex.differentiableAt_sqrt (Or.inl hCut)).restrictScalars ℝ)
    |>.comp_differentiableWithinAt (t : ℝ) hQ
  have hv := hr.mul hsqrt
  have he (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) :
      nearZeroRealCurve q.root i u = r u * sqrt (1 + Q u) := by
    rw [nearZeroRealCurve_at _ _ hu]
    change nearZeroMovingRoot i s x u (q.correction i ⟨u, hu⟩) = r u * sqrt (1 + Q u)
    unfold nearZeroMovingRoot prefixAnchoredRoot prefixRootFactor
    dsimp only [Q, r]
    rw [nearZeroRealCurve_at _ _ hu, q.energy_apply]
    congr 3
    ring
  exact hv.congr he (he t t.property)

set_option maxHeartbeats 1000000 in
-- Differentiating the actual square identity supplies the native timed ODE for the chosen sheet.
lemma NearZeroVolterraData.candidate_system {s x : ℂ}
    {hs : NearZeroInitial nearZeroRadius s x} (q : NearZeroVolterraData s x hs)
    (i : Fin 7) (t : PrefixTime) :
    HasDerivWithinAt
      (candidatePrefixPathJet (positivePieceCoordinate i) (nearZeroRealCurve q.root i))
      (prefixTimedNativeRHS (nearZeroRealCurve q.position i)
        (fun u => positivePieceVelocity i u / nearZeroRealCurve q.root i u) t
        (candidatePrefixPathJet (positivePieceCoordinate i) (nearZeroRealCurve q.root i) t))
      (Icc (0 : ℝ) 1) t := by
  have hv := (q.root_differentiableWithinAt i t).hasDerivWithinAt
  have hγ := (positivePieceCoordinate_hasDerivAt i (t : ℝ)).hasDerivWithinAt
    (s := Icc (0 : ℝ) 1)
  have hn : nearZeroRealCurve q.root i t ≠ 0 := by
    rw [nearZeroRealCurve_at _ _ t.property]
    exact nearZeroRootFamily_nonzero hs q.correction q.factor_control i t
  have hsq (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) :
      nearZeroRealCurve q.root i u ^ 2 = nearZeroRealCurve q.energy i u +
        positivePieceCoordinate i u ^ 2 + positivePieceCoordinate i u ^ 3 / 3 := by
    rw [nearZeroRealCurve_at _ _ hu, nearZeroRealCurve_at _ _ hu, q.root_square]
    unfold nativeCubic
    ring
  have hcubic := (((q.energy_hasDerivWithinAt i t).add (hγ.pow 2)).add
    ((hγ.pow 3).div_const 3)).congr_of_mem (fun u hu => hsq u hu) t.property
  have heq := (uniqueDiffOn_Icc_zero_one (t : ℝ) t.property).eq_deriv (Icc (0 : ℝ) 1)
    (hv.pow 2) hcubic
  have hvel : derivWithin (nearZeroRealCurve q.root i) (Icc (0 : ℝ) 1) t =
      (positivePieceVelocity i t / nearZeroRealCurve q.root i t) *
        (positivePieceCoordinate i t + positivePieceCoordinate i t ^ 2 / 2 -
          nearZeroRealCurve q.root i t / nearZeroRealCurve q.position i t +
          (392 / 625 : ℂ) / nearZeroRealCurve q.position i t ^ 4) := by
    apply mul_left_cancel₀ hn
    have hcancel : nearZeroRealCurve q.root i t *
        (positivePieceVelocity i t / nearZeroRealCurve q.root i t) = positivePieceVelocity i t := by
      field_simp [hn]
    rw [← mul_assoc, hcancel]
    simp only [nearZeroRealCurve_at _ _ t.property] at heq ⊢
    linear_combination heq / 2
  apply hasDerivWithinAt_pi.mpr
  intro j
  fin_cases j
  · change HasDerivWithinAt (positivePieceCoordinate i)
      ((positivePieceVelocity i t / nearZeroRealCurve q.root i t) * nearZeroRealCurve q.root i t)
      (Icc (0 : ℝ) 1) t
    convert hγ using 1
    field_simp [hn]
  · change HasDerivWithinAt (nearZeroRealCurve q.root i)
      ((positivePieceVelocity i t / nearZeroRealCurve q.root i t) * _)
      (Icc (0 : ℝ) 1) t
    rwa [hvel] at hv


set_option maxHeartbeats 1000000 in
-- A bounded continuous candidate excludes the first genuine pole along this general path.
lemma NearZeroVolterraData.identify_piece {s x : ℂ} {hs : NearZeroInitial nearZeroRadius s x}
    (q : NearZeroVolterraData s x hs) (hx : 2 ≤ ‖x‖) (i : Fin 7)
    (ha : AnalyticAt ℂ (actualNativeSolution .upper) (q.position i ⟨0, by norm_num⟩))
    (hh : actualNativeSolution .upper (q.position i ⟨0, by norm_num⟩) = positivePieceCoordinate i 0)
    (hv : deriv (actualNativeSolution .upper) (q.position i ⟨0, by norm_num⟩) =
      q.root i ⟨0, by norm_num⟩) :
    ∀ t : PrefixTime, AnalyticAt ℂ (actualNativeSolution .upper) (q.position i t) ∧
      actualNativeSolution .upper (q.position i t) = positivePieceCoordinate i t ∧
      deriv (actualNativeSolution .upper) (q.position i t) = q.root i t ∧
      actualNativeEnergy .upper (q.position i t) = q.energy i t := by
  let a := min 1 (Real.sqrt ‖s‖)
  have hap : 0 < a := lt_min (by norm_num) (Real.sqrt_pos.mpr hs.1)
  let X := nearZeroRealCurve q.position i
  let V := nearZeroRealCurve q.root i
  let D := fun u => positivePieceVelocity i u / V u
  have hVn (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) : V u ≠ 0 := by
    dsimp only [V]
    rw [nearZeroRealCurve_at _ _ hu]
    exact nearZeroRootFamily_nonzero hs q.correction q.factor_control i ⟨u, hu⟩
  have hVl (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) : a / 100 ≤ ‖V u‖ := by
    dsimp only [V]
    rw [nearZeroRealCurve_at _ _ hu]
    exact (div_le_div_of_nonneg_right (nearZeroWeight_uniform_lower hs.1 i u) (by norm_num))
      |>.trans (nearZero_moving_root_bounds hs i hu
        (nearZeroRootFamily_factor q.correction q.factor_control i ⟨u, hu⟩)).1
  have hXd (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) :
      HasDerivWithinAt X (D u) (Icc (0 : ℝ) 1) u := by
    have hd := q.position_hasDerivWithinAt i ⟨u, hu⟩
    simpa only [X, D, V, nearZeroRealCurve_at _ _ hu] using hd
  have hcd (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) :
      HasDerivWithinAt (candidatePrefixPathJet (positivePieceCoordinate i) V)
        (prefixTimedNativeRHS X D u (candidatePrefixPathJet (positivePieceCoordinate i) V u))
        (Icc (0 : ℝ) 1) u := q.candidate_system i ⟨u, hu⟩
  have hc : ContinuousOn (candidatePrefixPathJet (positivePieceCoordinate i) V)
      (Icc (0 : ℝ) 1) := fun u hu => (hcd u hu).continuousWithinAt
  have hslit (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) :
      X u / (PainleveNativeActual.action : ℂ) ∈ slitPlane := by
    have hIm := q.position_im_neg i ⟨u, hu⟩
    dsimp only [X]
    rw [nearZeroRealCurve_at _ _ hu]
    right
    simpa only [Complex.div_ofReal_im] using
      div_ne_zero hIm.ne PainleveNativeActual.action_pos.ne'
  have hXn (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) : 1 ≤ ‖X u‖ := by
    have hn := nearZeroPositionFamily_norm_lower hs q.correction q.factor_control
      q.position_large i ⟨u, hu⟩
    dsimp only [X]
    rw [nearZeroRealCurve_at _ _ hu]
    change ‖x‖ / 2 ≤ ‖q.position i ⟨u, hu⟩‖ at hn
    linarith
  have hDn (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) : ‖D u‖ ≤ 3000 / a := by
    change ‖positivePieceVelocity i u / V u‖ ≤ _
    rw [norm_div]
    apply (div_le_iff₀ (norm_pos_iff.mpr (hVn u hu))).mpr
    have hm := mul_le_mul_of_nonneg_left (hVl u hu) (show 0 ≤ 3000 / a by positivity)
    have hid : 3000 / a * (a / 100) = 30 := by field_simp; norm_num
    rw [hid] at hm
    exact (seven_velocity_norm i u).trans hm
  have hcn (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) :
      ‖candidatePrefixPathJet (positivePieceCoordinate i) V u‖ ≤ 40 := by
    apply (pi_norm_le_iff_of_nonneg (by norm_num)).mpr
    intro j
    fin_cases j
    · exact (positiveCoordinate_norm i hu).trans (by norm_num)
    · dsimp only [candidatePrefixPathJet]
      change ‖V u‖ ≤ 40
      dsimp only [V]
      rw [nearZeroRealCurve_at _ _ hu]
      exact nearZeroRootFamily_norm_point hs q.correction q.factor_control i ⟨u, hu⟩
  have hY0 : actualPrefixPathJet X 0 = candidatePrefixPathJet (positivePieceCoordinate i) V 0 := by
    ext j
    fin_cases j
    · change actualNativeSolution .upper (X 0) = positivePieceCoordinate i 0
      simpa only [X, nearZeroRealCurve_at _ _ (by norm_num : (0 : ℝ) ∈ Icc (0 : ℝ) 1)] using hh
    · change deriv (actualNativeSolution .upper) (X 0) = V 0
      simpa only [X, V, nearZeroRealCurve_at _ _
        (by norm_num : (0 : ℝ) ∈ Icc (0 : ℝ) 1)] using hv
  have ha0 : AnalyticAt ℂ (actualNativeSolution .upper) (X 0) := by
    simpa only [X, nearZeroRealCurve_at _ _ (by norm_num : (0 : ℝ) ∈ Icc (0 : ℝ) 1)] using ha
  have hm := actual_upper_identify_continuous_path_finite X D (positivePieceCoordinate i) V
    (by positivity : (0 : ℝ) ≤ 3000 / a) (nearZeroRealCurve_continuous q.position i) hc
    hslit hXn hDn (fun u hu => positiveCoordinate_norm i hu) hcn hXd hcd ha0 hY0
  intro t
  obtain ⟨hreg, hmatch⟩ := hm t t.property
  have hval := congrArg (fun y : PrefixState => y 0) hmatch
  have hvel := congrArg (fun y : PrefixState => y 1) hmatch
  change actualNativeSolution .upper (X t) = positivePieceCoordinate i t at hval
  change deriv (actualNativeSolution .upper) (X t) = V t at hvel
  simp only [X, V, nearZeroRealCurve_at _ _ t.property] at hreg hval hvel
  refine ⟨hreg, hval, hvel, ?_⟩
  unfold actualNativeEnergy nativeEnergy nativeEnergyPolynomial
  rw [hval, hvel]
  have hsq := q.root_square i t
  unfold nativeCubic at hsq
  linear_combination hsq


set_option maxHeartbeats 800000 in
-- All seven pieces use the same initial s,x and the same centered fixed point.
theorem NearZeroVolterraData.identify_cycle {s x : ℂ}
    {hs : NearZeroInitial nearZeroRadius s x} (q : NearZeroVolterraData s x hs)
    (hx : 1000000000000 ≤ ‖x‖)
    (ha : AnalyticAt ℂ (actualNativeSolution .upper) x)
    (hh : actualNativeSolution .upper x = -4)
    (hv : deriv (actualNativeSolution .upper) x = positivePieceRoot 0 s 0) :
    ∀ (i : Fin 7) (t : PrefixTime),
      AnalyticAt ℂ (actualNativeSolution .upper) (q.position i t) ∧
      actualNativeSolution .upper (q.position i t) = positivePieceCoordinate i t ∧
      deriv (actualNativeSolution .upper) (q.position i t) = q.root i t ∧
      actualNativeEnergy .upper (q.position i t) = q.energy i t := by
  intro i
  induction i using Fin.induction with
  | zero =>
      apply q.identify_piece (by linarith) 0
      · rwa [q.position_base]
      · rwa [q.position_base, positive_base_coordinate]
      · rwa [q.position_base, q.root_base]
  | succ i ih =>
      have hend := ih ⟨1, by norm_num⟩
      apply q.identify_piece (by linarith) i.succ
      · rw [← q.position_join i]
        exact hend.1
      · rw [← q.position_join i]
        exact hend.2.1.trans (by rw [positivePieceCoordinate_join, nearZero_next_cast])
      · rw [← q.position_join i, ← q.root_join hx i]
        exact hend.2.2.1

/-- The return statement retains the complete ordinary realization and both paper scales. -/
def IsActualNearZeroCycle {s x : ℂ} {hs : NearZeroInitial nearZeroRadius s x}
    (q : NearZeroVolterraData s x hs) : Prop :=
  (∀ (i : Fin 7) (t : PrefixTime),
    AnalyticAt ℂ (actualNativeSolution .upper) (q.position i t) ∧
    actualNativeSolution .upper (q.position i t) = positivePieceCoordinate i t ∧
    deriv (actualNativeSolution .upper) (q.position i t) = q.root i t ∧
    actualNativeEnergy .upper (q.position i t) = q.energy i t) ∧
  (∀ (i : Fin 7) (t : PrefixTime),
    ‖q.energy i t - (s - 2 * positivePartialJ i s t / x)‖ ≤
      nearZeroEnergyConstant * nearZeroLog ‖x‖ / ‖x‖ ^ 2) ∧
  (∀ (i : Fin 7) (t : PrefixTime),
    ‖q.position i t - x - positivePartialL i s t‖ ≤ 2000000000000 / (‖x‖ * ‖s‖)) ∧
  (∀ (i : Fin 7) (t : PrefixTime),
    actualNativeSolution .upper (q.position i t) = -4 ↔
      (i = 0 ∧ (t : ℝ) = 0) ∨ (i = 6 ∧ (t : ℝ) = 1))

theorem exists_actual_nearZero_cycle : ∃ T : ℝ, 0 < T ∧
    ∀ (s x : ℂ) (hs : NearZeroInitial nearZeroRadius s x), T ≤ ‖x‖ →
      AnalyticAt ℂ (actualNativeSolution .upper) x → actualNativeSolution .upper x = -4 →
      deriv (actualNativeSolution .upper) x = positivePieceRoot 0 s 0 →
      ∃ q : NearZeroVolterraData s x hs, IsActualNearZeroCycle q := by
  obtain ⟨T, hT, hflow⟩ := exists_nearZero_volterra_data
  refine ⟨max T 1000000000000, lt_of_lt_of_le hT (le_max_left _ _), ?_⟩
  intro s x hs hx ha hh hv
  obtain ⟨q⟩ := hflow s x hs ((le_max_left _ _).trans hx)
  have hm := q.identify_cycle ((le_max_right _ _).trans hx) ha hh hv
  refine ⟨q, hm, q.energy_83, q.time_90, ?_⟩
  intro i t
  rw [(hm i t).2.1]
  exact positive_base_first_hit i t.property


lemma NearZeroVolterraData.two_integrals {s x : ℂ} {hs : NearZeroInitial nearZeroRadius s x}
    (q : NearZeroVolterraData s x hs) (i : Fin 7) (t : PrefixTime) :
    q.position i t = q.position i ⟨0, by norm_num⟩ +
      ∫ u : ℝ in (0 : ℝ)..(t : ℝ), positivePieceVelocity i u / nearZeroRealCurve q.root i u ∧
    q.energy i t = q.energy i ⟨0, by norm_num⟩ +
      ∫ u : ℝ in (0 : ℝ)..(t : ℝ), positivePieceVelocity i u *
        (-2 * nearZeroRealCurve q.root i u / nearZeroRealCurve q.position i u +
          (784 / 625 : ℂ) / nearZeroRealCurve q.position i u ^ 4) := by
  let X := nearZeroRealCurve q.position i
  let V := nearZeroRealCurve q.root i
  have hXc : ContinuousOn X (Icc (0 : ℝ) 1) :=
    (nearZeroRealCurve_continuous q.position i).continuousOn
  have hVc : ContinuousOn V (Icc (0 : ℝ) 1) :=
    (nearZeroRealCurve_continuous q.root i).continuousOn
  have hXn (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) : X u ≠ 0 := by
    dsimp only [X]
    rw [nearZeroRealCurve_at _ _ hu]
    exact nearZeroPositionFamily_nonzero hs q.correction q.factor_control q.position_large i ⟨u, hu⟩
  have hVn (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) : V u ≠ 0 := by
    dsimp only [V]
    rw [nearZeroRealCurve_at _ _ hu]
    exact nearZeroRootFamily_nonzero hs q.correction q.factor_control i ⟨u, hu⟩
  have hD := (seven_velocity_continuous i).continuousOn.div hVc hVn
  have hF : ContinuousOn (fun u => positivePieceVelocity i u *
      (-2 * V u / X u + (784 / 625 : ℂ) / X u ^ 4)) (Icc (0 : ℝ) 1) :=
    (seven_velocity_continuous i).continuousOn.mul
    (((continuousOn_const.mul hVc).div hXc hXn).add
      (continuousOn_const.div (hXc.pow 4) (fun u hu => pow_ne_zero 4 (hXn u hu))))
  have hXI := prefix_integral_of_within X (fun u => positivePieceVelocity i u / V u) hXc hD
    (fun u hu => by simpa only [X, V, nearZeroRealCurve_at _ _ hu] using
      q.position_hasDerivWithinAt i ⟨u, hu⟩)
  have hSI := prefix_integral_of_within (nearZeroRealCurve q.energy i)
    (fun u => positivePieceVelocity i u * (-2 * V u / X u + (784 / 625 : ℂ) / X u ^ 4))
    (nearZeroRealCurve_continuous q.energy i).continuousOn hF
    (fun u hu => by simpa only [X, V, nearZeroRealCurve_at _ _ hu] using
      q.energy_hasDerivWithinAt i ⟨u, hu⟩)
  have hx := hXI t t.property
  have hs' := hSI t t.property
  simpa only [X, V, nearZeroRealCurve_at _ _ t.property, nearZeroRealCurve_at _ _
    (by norm_num : (0 : ℝ) ∈ Icc (0 : ℝ) 1)] using And.intro hx hs'


lemma exists_nearZero_period_box : ∃ η : ℝ, 0 < η ∧ η ≤ nearZeroRadius ∧
    ∀ s : ℂ, 0 < s.im → ‖s‖ ≤ η →
      -5 ≤ (positiveNote9Period s).re ∧ (positiveNote9Period s).re ≤ -3 / 2 ∧
      |(positiveNote9Period s).im| ≤ 5 / 2 ∧ 1 ≤ ‖positiveNote9Period s‖ := by
  have hlim : Tendsto positiveNote9Period
      (𝓝[PainleveNativeLowerContour.lowerContourDomain] (0 : ℂ)) (𝓝 (-24 / 5 : ℂ)) := by
    exact nativeNote9CWPeriod_zero_limit.congr (fun s => (positiveNote9Period_eq s).symm)
  obtain ⟨δ, hδ, hclose⟩ := Metric.tendsto_nhdsWithin_nhds.mp hlim (1 / 10) (by norm_num)
  refine ⟨min nearZeroRadius (δ / 2), lt_min nearZeroRadius_pos (by positivity),
    min_le_left _ _, ?_⟩
  intro s hIm hs
  have hsR : ‖s‖ ≤ nearZeroRadius := hs.trans (min_le_left _ _)
  have hsD : s ∈ PainleveNativeLowerContour.lowerContourDomain :=
    ⟨hIm, by linarith [nearZeroRadius_small]⟩
  have hn : ‖positiveNote9Period s - (-24 / 5 : ℂ)‖ < 1 / 10 := by
    have hdist : dist s 0 < δ := by
      simpa only [dist_zero_right] using (hs.trans (min_le_right _ _)).trans_lt (by linarith)
    simpa only [dist_eq_norm] using hclose hsD hdist
  have hr := (Complex.abs_re_le_norm (positiveNote9Period s - (-24 / 5 : ℂ))).trans_lt hn
  have hi := (Complex.abs_im_le_norm (positiveNote9Period s - (-24 / 5 : ℂ))).trans_lt hn
  norm_num [Complex.sub_re, Complex.sub_im] at hr hi
  obtain ⟨hr₁, hr₂⟩ := abs_lt.mp hr
  have hJn := (neg_le_abs (positiveNote9Period s).re).trans (Complex.abs_re_le_norm _)
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

lemma NearZeroInitial.mono {η θ : ℝ} {s x : ℂ}
    (hs : NearZeroInitial η s x) (hη : η ≤ θ) :
    NearZeroInitial θ s x := ⟨hs.1, hs.2.1.trans hη, hs.2.2⟩

/-- The specified first return is ordinary, nontrivial, and keeps the positive base sheet. -/
def IsActualNearZeroReturn {s x : ℂ} {hs : NearZeroInitial nearZeroRadius s x}
    (q : NearZeroVolterraData s x hs) : Prop :=
  IsActualNearZeroCycle q ∧ q.position 6 ⟨1, by norm_num⟩ ≠ x ∧
  0 < (q.energy 6 ⟨1, by norm_num⟩).im ∧
  deriv (actualNativeSolution .upper) (q.position 6 ⟨1, by norm_num⟩) =
    positivePieceRoot 0 (q.energy 6 ⟨1, by norm_num⟩) 0

set_option maxHeartbeats 1000000 in
-- End-energy positivity and nontriviality follow from the original full period and the actual error.
lemma NearZeroVolterraData.return_endpoint {s x : ℂ}
    {hs : NearZeroInitial nearZeroRadius s x} (q : NearZeroVolterraData s x hs)
    (hx : 1000000000000 ≤ ‖x‖) (hc : IsActualNearZeroCycle q)
    (hJ : -5 ≤ (positiveNote9Period s).re ∧ (positiveNote9Period s).re ≤ -3 / 2 ∧
      |(positiveNote9Period s).im| ≤ 5 / 2 ∧ 1 ≤ ‖positiveNote9Period s‖) :
    IsActualNearZeroReturn q := by
  let t₁ : PrefixTime := ⟨1, by norm_num⟩
  let S := q.energy 6 t₁
  let Y := q.position 6 t₁
  have hxpos : 0 < ‖x‖ := by linarith
  have hxn : x ≠ 0 := norm_pos_iff.mp hxpos
  have hd : ‖q.correction 6 t₁‖ ≤ 1 / ‖x‖ :=
    (nearZero_family_eval_norm q.correction 6 t₁).trans q.correction_small
  have hS : S = s - 2 * positiveNote9Period s / x + q.correction 6 t₁ := by
    dsimp only [S, t₁]
    rw [q.energy_apply, nearZeroPredictor, positivePartialJ_end]
  have hpred := scalar_predictor_cone hs.2.2.1 hs.inverse_phase.1 hs.inverse_phase.2
    hJ.1 hJ.2.1 hJ.2.2.1
  have hpI : ‖s‖ / 2 + 1 / ‖x‖ ≤ (s - 2 * positiveNote9Period s / x).im := by
    simpa only [norm_inv, one_div, div_eq_mul_inv, one_mul] using hpred.1
  have hdI := (abs_le.mp ((Complex.abs_im_le_norm (q.correction 6 t₁)).trans hd)).1
  have hSI : 0 < S.im := by rw [hS]; simp only [Complex.add_im]; linarith [hs.1]
  have hSne : S ≠ s := by
    intro he
    have heδ : q.correction 6 t₁ = 2 * positiveNote9Period s / x := by
      rw [he] at hS
      linear_combination -hS
    rw [heδ, norm_div, norm_mul] at hd
    norm_num only [norm_ofNat] at hd
    have hh := (div_le_div_iff_of_pos_right hxpos).mp hd
    linarith [hJ.2.2.2]
  have hmatch := hc.1 6 t₁
  have hYne : Y ≠ x := by
    intro he
    have hbase := hc.1 0 ⟨0, by norm_num⟩
    have hSbase : actualNativeEnergy .upper x = s := by
      simpa only [q.position_base, q.energy_base] using hbase.2.2.2
    have hsame : S = s := by
      change q.energy 6 t₁ = s
      rw [← hmatch.2.2.2]
      change actualNativeEnergy .upper Y = s
      rw [he, hSbase]
    exact hSne hsame
  have hV : 0 < (q.root 6 t₁).im := by
    have hclose := nearZero_root_static_deviation hs q.correction q.factor_control
      q.correction_small 6 t₁
    have hw := nearZeroWeight_endpoint_lower hs.1 (6 : Fin 7) (Or.inr rfl)
    have hsmall : 960100 / (‖x‖ * nearZeroWeight 6 s 1) < 1 / 1000 := by
      apply (div_lt_iff₀ (mul_pos hxpos (nearZeroWeight_pos hs.1 6 1))).mpr
      nlinarith [mul_le_mul_of_nonneg_left hw hxpos.le]
    have hrJoin : positivePieceRoot 6 s 1 = positivePieceRoot 0 s 0 :=
      positivePieceRoot_join 6 hs.fullDomain
    have hbase := compact_base_root_im_lower
      (show s ∈ compactReturnDomain from ⟨hs.parameter.1, by linarith [hs.small]⟩)
    have hi := Complex.abs_im_le_norm (q.root 6 t₁ - positivePieceRoot 6 s 1)
    rw [hrJoin] at hclose hi
    have hi' := (abs_le.mp (hi.trans (hclose.trans hsmall.le))).1
    simp only [Complex.sub_im] at hi'
    linarith
  refine ⟨hc, hYne, hSI, ?_⟩
  have hh : actualNativeSolution .upper Y = -4 :=
    hmatch.2.1.trans ((positivePieceCoordinate_join 6).trans positive_base_coordinate)
  have hsActual : 0 < (actualNativeEnergy .upper Y).im := by rwa [hmatch.2.2.2]
  have hvActual : 0 < (deriv (actualNativeSolution .upper) Y).im := by rwa [hmatch.2.2.1]
  have hsheet := actual_positive_entrance_sheet hh hsActual hvActual
  change deriv (actualNativeSolution .upper) Y =
    positivePieceRoot 0 (actualNativeEnergy .upper Y) 0 at hsheet
  change deriv (actualNativeSolution .upper) Y = positivePieceRoot 0 S 0
  convert hsheet using 1
  exact congrArg (fun z => positivePieceRoot 0 z 0) hmatch.2.2.2.symm

/-- A true uniform return on the stated cone subclass of R1, with no assumed path or tube. -/
theorem exists_actual_nearZero_return : ∃ η T : ℝ, 0 < η ∧ η ≤ nearZeroRadius ∧ 0 < T ∧
    ∀ (s x : ℂ) (_hs : NearZeroInitial η s x), T ≤ ‖x‖ →
      AnalyticAt ℂ (actualNativeSolution .upper) x → actualNativeSolution .upper x = -4 →
      deriv (actualNativeSolution .upper) x = positivePieceRoot 0 s 0 →
      ∃ (hsR : NearZeroInitial nearZeroRadius s x) (q : NearZeroVolterraData s x hsR),
        IsActualNearZeroReturn q := by
  obtain ⟨η, hη, hηR, hperiod⟩ := exists_nearZero_period_box
  obtain ⟨T, hT, hflow⟩ := exists_actual_nearZero_cycle
  refine ⟨η, max T 1000000000000, hη, hηR,
    lt_of_lt_of_le hT (le_max_left _ _), ?_⟩
  intro s x hs hx ha hh hv
  obtain ⟨q, hq⟩ := hflow s x (hs.mono hηR) ((le_max_left _ _).trans hx) ha hh hv
  exact ⟨hs.mono hηR, q, q.return_endpoint ((le_max_right _ _).trans hx) hq
    (hperiod s hs.parameter.1 hs.2.1)⟩


lemma NearZeroVolterraData.logarithmic_time_bound {s x : ℂ}
    {hs : NearZeroInitial nearZeroRadius s x} (q : NearZeroVolterraData s x hs)
    (i : Fin 7) (t : PrefixTime) :
    ‖q.position i t - x‖ ≤ 51200 * (1 + Real.log (1 / ‖s‖)) := by
  let f := nearZeroVelocityFamily * nearZeroInverseFamily q.root
    (nearZeroRootFamily_nonzero hs q.correction q.factor_control)
  have hn := nearZeroIntegralFamily_weight_one hs.1 (hs.small.trans (by norm_num))
    (B := 100) (by norm_num) f (fun j u => by
      change ‖positivePieceVelocity j u * (q.root j u)⁻¹‖ ≤ _
      rw [norm_mul]
      exact (mul_le_mul_of_nonneg_left
        (nearZeroRootFamily_inverse_point hs q.correction q.factor_control j u)
        (norm_nonneg _)).trans_eq (by unfold nearZeroDensity; ring))
  have he : q.position i t - x = nearZeroIntegralFamily f i t := by
    change (x + nearZeroIntegralFamily f i t) - x = _
    ring
  rw [he]
  exact (nearZero_family_eval_norm _ i t).trans (hn.trans_eq (by ring))

lemma NearZeroVolterraData.energy_increment_coordinates {s x : ℂ}
    {hs : NearZeroInitial nearZeroRadius s x} (q : NearZeroVolterraData s x hs) :
    |(q.energy 6 ⟨1, by norm_num⟩ - s + 2 * positiveNote9Period s / x).re| ≤
      nearZeroEnergyConstant * nearZeroLog ‖x‖ / ‖x‖ ^ 2 ∧
    |(q.energy 6 ⟨1, by norm_num⟩ - s + 2 * positiveNote9Period s / x).im| ≤
      nearZeroEnergyConstant * nearZeroLog ‖x‖ / ‖x‖ ^ 2 := by
  have hn := q.energy_83 6 ⟨1, by norm_num⟩
  rw [positivePartialJ_end] at hn
  have he : q.energy 6 ⟨1, by norm_num⟩ - (s - 2 * positiveNote9Period s / x) =
      q.energy 6 ⟨1, by norm_num⟩ - s + 2 * positiveNote9Period s / x := by ring
  rw [he] at hn
  exact ⟨(Complex.abs_re_le_norm _).trans hn, (Complex.abs_im_le_norm _).trans hn⟩

end WP.Analysis.PainleveNearZeroReturn
