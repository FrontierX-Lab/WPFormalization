import Papers.WP.Proof.Spectral.Hecke.Poincare.HeckeAbscissaEstimates
import Papers.WP.Proof.Spectral.Hecke.Poincare.WidthInteriorUpperBound

/-! Joint level-sum continuity, strict width monotonicity, and continuity
of the original Hecke exponent for widths greater than two. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
open Filter Set
open scoped Topology

namespace WP.V5.Spectral.HeckePoincareProof
open WP.V5.Task2.CriticalMoving

private theorem rpow_pow_comm {a : ℝ} (ha : 0 ≤ a) (s : ℝ) (n : ℕ) :
    (a^s)^n = (a^n)^s := by
  rw [← Real.rpow_mul_natCast ha,← Real.rpow_natCast_mul ha,mul_comm]

private theorem wordPressure_width_upper {w v s : ℝ}
    (hw : 2 < w) (hwv : w ≤ v) (hs : 1/2 < s) (n : ℕ) :
    wordPressure v s n ≤ ((((v+2)/(w+2))^(-2*s))^n) * wordPressure w s n := by
  have hv : 2 ≤ v := hw.le.trans hwv
  have hr : 0 < (v+2)/(w+2) := div_pos (by linarith) (by linarith)
  unfold wordPressure
  rw [← tsum_mul_left]
  exact (wordPressure_level_summable hv hs _).tsum_le_tsum (fun ds => by
      unfold conePoincareWeight
      rw [rpow_pow_comm hr.le,← Real.mul_rpow (pow_nonneg hr.le _) (wordSize_pos hw.le ds.val).le]
      have h := (wordSize_width_comparison hw hwv ds.val).1
      rw [ds.property] at h
      exact Real.rpow_le_rpow_of_nonpos (mul_pos (pow_pos hr _) (wordSize_pos hw.le ds.val)) h (by linarith))
    ((wordPressure_level_summable hw.le hs _).mul_left _)

private theorem wordPressure_exponent_lower {w s t : ℝ}
    (hw : 2 < w) (hs : 1/2 < s) (hst : s < t) (n : ℕ) :
    (((w-1)^(2*(t-s)))^n) * wordPressure w t n ≤ wordPressure w s n := by
  have hwt : 0 < w-1 := by linarith
  have ht := hs.trans hst
  unfold wordPressure
  rw [← tsum_mul_left]
  exact ((wordPressure_level_summable hw.le ht _).mul_left _).tsum_le_tsum (fun ds => by
    unfold conePoincareWeight
    rw [rpow_pow_comm hwt.le, show -2*s=(-2*t)+(2*(t-s)) by ring,Real.rpow_add (wordSize_pos hw.le ds.val),mul_comm]
    apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg (wordSize_pos hw.le ds.val).le _)
    have h := wordSize_ge_pow hw.le ds.val
    rw [ds.property] at h
    exact Real.rpow_le_rpow (pow_nonneg hwt.le _) h (by linarith))
    (wordPressure_level_summable hw.le hs _)

private theorem pressure_continuousAt {w s : ℝ} (hw : 2 < w) (hs : 1/2 < s) (n : ℕ) :
    ContinuousAt (fun p : ℝ × ℝ => wordPressure p.1 p.2 n) (w,s) := by
  obtain ⟨s₀,hs₀,h₀s⟩ := exists_between hs
  exact (continuousOn_wordPressure hs₀ n (w,s) ⟨hw.le,h₀s.le⟩).continuousAt
    (prod_mem_nhds (Ici_mem_nhds hw) (Ici_mem_nhds h₀s))

private theorem pressure_bound_continuousAt {w s : ℝ} (hw : 2 < w) (hs : 1/2 < s) (n : ℕ) :
    ContinuousAt (fun p : ℝ × ℝ => (coneBalance p.1/2)^(-2*p.2) * wordPressure p.1 p.2 n) (w,s) := by
  have hc : ContinuousAt (fun p : ℝ × ℝ => coneBalance p.1/2) (w,s) := by
    unfold coneBalance
    have h₁ : ContinuousAt (fun p : ℝ × ℝ => (p.1-2)/(p.1+2)) (w,s) :=
      (continuous_fst.sub continuous_const).continuousAt.div
        (continuous_fst.add continuous_const).continuousAt (by change w+2 ≠ 0; linarith)
    exact h₁.div_const 2
  have hp : coneBalance w/2 ≠ 0 := (div_pos (coneBalance_pos hw) two_pos).ne'
  exact (hc.rpow (continuous_const.mul continuous_snd).continuousAt (Or.inl hp)).mul
    (pressure_continuousAt hw hs n)

private theorem nhds_exists_gt {a : ℝ} {P : ℝ → Prop} (h : ∀ᶠ x in 𝓝 a, P x) :
    ∃ t, a < t ∧ P t := by
  obtain ⟨r,hr,h⟩ := Metric.eventually_nhds_iff.1 h
  have ht : dist (a+r/2) a < r := by rw [Real.dist_eq,add_sub_cancel_left,abs_of_pos (half_pos hr)]; linarith
  exact ⟨a+r/2,by linarith,h ht⟩

private theorem nhds_exists_lt {a : ℝ} {P : ℝ → Prop} (h : ∀ᶠ x in 𝓝 a, P x) :
    ∃ t, t < a ∧ P t := by
  obtain ⟨r,hr,h⟩ := Metric.eventually_nhds_iff.1 h
  have ht : dist (a-r/2) a < r := by
    rw [Real.dist_eq,show a-r/2-a=-(r/2) by ring,abs_neg,abs_of_pos (half_pos hr)]
    linarith
  exact ⟨a-r/2,by linarith,h ht⟩

private theorem exists_small_pressure_of_converges {w s : ℝ} (hw : 2 < w) (hs : 1/2 < s)
    (hP : PoincareConverges w s) :
    ∃ n : ℕ, 0 < n ∧ (coneBalance w/2)^(-2*s) * wordPressure w s n < 1 := by
  have hZ := (actual_poincare_iff_pressure_summable hw.le hs).1 hP
  have h₁ := (hZ.mul_left ((coneBalance w/2)^(-2*s))).tendsto_atTop_zero
  obtain ⟨n,hn,hSmall⟩ := ((eventually_gt_atTop (0:ℕ)).and (h₁.eventually (gt_mem_nhds zero_lt_one))).exists
  exact ⟨n,hn,hSmall⟩

private theorem exists_large_pressure_below_exponent {w s : ℝ} (hw : 2 < w) (hs : 1/2 < s)
    (hExponent : s < heckeExponent w) : ∃ n : ℕ, 0 < n ∧ 1 < wordPressure w s n := by
  obtain ⟨t,hst,ht⟩ := exists_between hExponent
  have htPos := hs.trans hst
  have hNC : ¬PoincareConverges w t :=
    fun hp => ht.not_ge (heckeExponent_le_of_converges (by linarith) hp)
  let B := (coneBalance w/2)^(-2*t)
  have hB : 0 < B := Real.rpow_pos_of_pos (div_pos (coneBalance_pos hw) two_pos) _
  have hG : ∀ n : ℕ, 0 < n → B⁻¹ ≤ wordPressure w t n := by
    intro n hn
    have hn' : 1 ≤ B * wordPressure w t n :=
      le_of_not_gt (fun h => hNC (actualPoincare_of_small_pressure hw htPos hn h))
    rw [← one_div,div_le_iff₀ hB,mul_comm]
    exact hn'
  let q := (w-1)^(2*(t-s))
  have hq : 1 < q := Real.one_lt_rpow (by linarith) (by linarith)
  have hPow := (tendsto_pow_atTop_atTop_of_one_lt hq).eventually_gt_atTop B
  obtain ⟨n,hn,hnB⟩ := ((eventually_gt_atTop (0:ℕ)).and hPow).exists
  refine ⟨n,hn,?_⟩
  have h₁ : 1 < q^n * B⁻¹ := by
    rw [← div_eq_mul_inv,lt_div_iff₀ hB,one_mul]
    exact hnB
  exact h₁.trans_le ((mul_le_mul_of_nonneg_left (hG n hn) (pow_nonneg (zero_le_one.trans hq.le) _)).trans
    (wordPressure_exponent_lower hw hs hst n))

private theorem pressure_exponent_le_one {w : ℝ} (hw : 2 < w) {n : ℕ} (hn : 0 < n) :
    wordPressure w (heckeExponent w) n ≤ 1 := by
  let s := heckeExponent w
  have hs : 1/2 < s := hecke_exponent_gt_half hw.le
  by_contra! h
  have hV : ContinuousAt (fun t : ℝ => wordPressure w t n) s :=
    (pressure_continuousAt hw hs n).comp (continuousAt_const.prodMk continuousAt_id)
  have hNear : ∀ᶠ t in 𝓝 s, 1 < wordPressure w t n := hV.eventually (lt_mem_nhds h)
  obtain ⟨t,hst,hT⟩ := nhds_exists_gt hNear
  exact not_actualPoincare_of_large_pressure hw.le (hs.trans hst) hn hT
    (hecke_converges_of_lt_exponent (hecke_convergence_nonempty hw.le) hst)

theorem hecke_exponent_strictly_decreases {w v : ℝ} (hw : 2 < w) (hwv : w < v) :
    heckeExponent v < heckeExponent w := by
  let s := heckeExponent w
  have hs : 1/2 < s := hecke_exponent_gt_half hw.le
  have hv : 2 < v := hw.trans hwv
  let q := (v+2)/(w+2)
  have hq : 1 < q := (one_lt_div (show 0 < w+2 by linarith)).mpr (by linarith)
  let a := q^(-2*s)
  have ha₀ : 0 < a := Real.rpow_pos_of_pos (zero_lt_one.trans hq) _
  have ha₁ : a < 1 := Real.rpow_lt_one_of_one_lt_of_neg hq (by linarith)
  let C := (coneBalance v/2)^(-2*s)
  have hC : 0 ≤ C := Real.rpow_nonneg (div_pos (coneBalance_pos hv) two_pos).le _
  have hLim : Tendsto (fun n : ℕ => C*a^n) atTop (𝓝 0) :=
    ((summable_geometric_of_lt_one ha₀.le ha₁).mul_left C).tendsto_atTop_zero
  obtain ⟨n,hn,hn'⟩ := ((eventually_gt_atTop (0:ℕ)).and (hLim.eventually (gt_mem_nhds zero_lt_one))).exists
  have hP : C * wordPressure v s n < 1 := by
    have h₁ := wordPressure_width_upper hw hwv.le hs n
    have h₂ : a^n * wordPressure w s n ≤ a^n := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left (pressure_exponent_le_one hw hn) (pow_nonneg ha₀.le n)
    exact (mul_le_mul_of_nonneg_left (h₁.trans h₂) hC).trans_lt hn'
  have hCt : ContinuousAt (fun t : ℝ => (coneBalance v/2)^(-2*t) * wordPressure v t n) s :=
    (pressure_bound_continuousAt hv hs n).comp (continuousAt_const.prodMk continuousAt_id)
  have hMem : ∀ᶠ t : ℝ in 𝓝 s, 1/2 < t := Ioi_mem_nhds hs
  have hNear := hMem.and (hCt.eventually (gt_mem_nhds hP))
  obtain ⟨t,ht,htPos,htP⟩ := nhds_exists_lt hNear
  have hConv := actualPoincare_of_small_pressure hv htPos hn htP
  exact (heckeExponent_le_of_converges (by linarith) hConv).trans_lt ht

theorem hecke_exponent_le_one {w : ℝ} (hw : 2 ≤ w) : heckeExponent w ≤ 1 := by
  by_contra! h
  obtain ⟨s,hs,hlt⟩ := exists_between h
  have hC : PoincareConverges w s := by
    rcases hw.eq_or_lt with rfl|h'
    · exact width_two_poincare_converges hs
    · exact width_gt_two_poincare_converges h' hs
  exact hlt.not_ge (heckeExponent_le_of_converges (by linarith) hC)

theorem hecke_exponent_lt_one {w : ℝ} (hw : 2 < w) : heckeExponent w < 1 := by
  let v := (2+w)/2
  have hv : 2 < v := by dsimp [v]; linarith
  have hvw : v < w := by dsimp [v]; linarith
  exact (hecke_exponent_strictly_decreases hv hvw).trans_le (hecke_exponent_le_one hv.le)

theorem hecke_exponent_continuousAt {w : ℝ} (hw : 2 < w) : ContinuousAt heckeExponent w := by
  apply tendsto_order.2
  constructor
  · intro a ha
    have hm : max a (1/2) < heckeExponent w := max_lt_iff.2 ⟨ha,hecke_exponent_gt_half hw.le⟩
    obtain ⟨s,hs,hsw⟩ := exists_between hm
    have hs₀ : 1/2 < s := (le_max_right _ _).trans_lt hs
    obtain ⟨n,hn,hZ⟩ := exists_large_pressure_below_exponent hw hs₀ hsw
    have hMap : ContinuousAt (fun v : ℝ => (v,s)) w := continuousAt_id.prodMk continuousAt_const
    have hCont : ContinuousAt (fun v : ℝ => wordPressure v s n) w :=
      ContinuousAt.comp' (f := fun v : ℝ => (v,s)) (pressure_continuousAt hw hs₀ n) hMap
    filter_upwards [Ioi_mem_nhds hw,hCont.eventually (lt_mem_nhds hZ)] with v hv hvZ
    have hv' : 2 < v := hv
    have hN := not_actualPoincare_of_large_pressure hv'.le hs₀ hn hvZ
    exact ((le_max_left _ _).trans_lt hs).trans_le (heckeExponent_ge_of_not_converges (hecke_convergence_nonempty hv'.le) hN)
  · intro a ha
    obtain ⟨s,hs,hs₀⟩ := exists_between ha
    have hsPos : 1/2 < s := (hecke_exponent_gt_half hw.le).trans hs
    have hConv := hecke_converges_of_lt_exponent (hecke_convergence_nonempty hw.le) hs
    obtain ⟨n,hn,hC⟩ := exists_small_pressure_of_converges hw hsPos hConv
    have hMap : ContinuousAt (fun v : ℝ => (v,s)) w := continuousAt_id.prodMk continuousAt_const
    have hCont : ContinuousAt (fun v : ℝ => (coneBalance v/2)^(-2*s) * wordPressure v s n) w :=
      ContinuousAt.comp' (f := fun v : ℝ => (v,s)) (pressure_bound_continuousAt hw hsPos n) hMap
    filter_upwards [Ioi_mem_nhds hw,hCont.eventually (gt_mem_nhds hC)] with v hv hvC
    exact (heckeExponent_le_of_converges (by linarith) (actualPoincare_of_small_pressure hv hsPos hn hvC)).trans_lt hs₀

#print axioms hecke_exponent_strictly_decreases
#print axioms hecke_exponent_continuousAt
#print axioms hecke_exponent_lt_one

end WP.V5.Spectral.HeckePoincareProof
