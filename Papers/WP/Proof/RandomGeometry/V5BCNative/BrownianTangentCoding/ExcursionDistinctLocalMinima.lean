import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianTangentCoding.ExcursionBridgePairMinimum
import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianTangentCoding.ExcursionRadialInterior
import Mathlib.Topology.Order.LocalExtr
import Mathlib.Topology.UnitInterval

/-! Distinct local minima of the same normalized radial excursion.
The argument separates them by rational compact intervals and uses a
nonvanishing coordinate on a smaller interval of the later minimum. -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1300000

open Set Filter MeasureTheory Metric WithLp TopologicalSpace
open scoped NNReal ENNReal Topology unitInterval

namespace WP.V5.Brownian.TangentCoding

private abbrev Excursion := C(ℝ, ℝ)
private abbrev excursionMeasure := normalizedExcursionRadialBridgeLaw.toMeasure
private def ratTime (q : ℚ) : ℝ≥0 := (q : ℝ).toNNReal

private def intervalMinimum (e : Excursion) (a b : ℝ≥0) : ℝ :=
  sInf (range (fun x : Icc a b => e (x.val : ℝ)))

private theorem continuous_restrict_time (e : Excursion) (a b : ℝ≥0) :
    Continuous (fun x : Icc a b => e (x.val : ℝ)) := by fun_prop

private theorem intervalMinimum_attains (e : Excursion) {a b : ℝ≥0} (hab : a ≤ b) :
    ∃ x : Icc a b, e (x.val : ℝ) = intervalMinimum e a b := by
  let _ : CompactSpace (Icc a b) := isCompact_iff_compactSpace.mp isCompact_Icc
  let _ : Nonempty (Icc a b) := ⟨⟨a, ⟨le_rfl, hab⟩⟩⟩
  exact (isCompact_range (continuous_restrict_time e a b)).sInf_mem (range_nonempty _)

private theorem intervalMinimum_le (e : Excursion) {a b : ℝ≥0} (x : Icc a b) :
    intervalMinimum e a b ≤ e (x.val : ℝ) := by
  let _ : CompactSpace (Icc a b) := isCompact_iff_compactSpace.mp isCompact_Icc
  exact csInf_le (isCompact_range (continuous_restrict_time e a b)).bddBelow (mem_range_self _)

private theorem intervalMinimum_eq_of_min_on (e : Excursion) {a b : ℝ≥0}
    (x : Icc a b) (hx : ∀ y : Icc a b, e (x.val : ℝ) ≤ e (y.val : ℝ)) :
    intervalMinimum e a b = e (x.val : ℝ) := by
  apply le_antisymm (intervalMinimum_le e x)
  let _ : Nonempty (Icc a b) := ⟨x⟩
  unfold intervalMinimum
  apply le_csInf (range_nonempty (fun y : Icc a b => e (y.val : ℝ)))
  rintro _ ⟨y,rfl⟩
  exact hx y

private theorem measurable_intervalMinimum (a b : ℝ≥0) (hab : a ≤ b) :
    Measurable (fun e : Excursion => intervalMinimum e a b) := by
  let J := Icc a b
  obtain ⟨D, hD, hdense⟩ := exists_countable_dense (α := J)
  let _ : Countable D := hD.to_subtype
  apply measurable_of_Iio
  intro r
  change MeasurableSet {e : Excursion | intervalMinimum e a b < r}
  have hEq : {e : Excursion | intervalMinimum e a b < r} =
      ⋃ x : D, {e : Excursion | e (x.val.val : ℝ) < r} := by
    ext e
    simp only [mem_ofPred_eq, mem_iUnion]
    constructor
    · intro he
      let U := {x : J | e (x.val : ℝ) < r}
      have hOpen : IsOpen U := isOpen_lt (continuous_restrict_time e a b) continuous_const
      obtain ⟨x, hx⟩ := intervalMinimum_attains e hab
      obtain ⟨y, hy, hy'⟩ := hdense.exists_mem_open hOpen ⟨x, hx.trans_lt he⟩
      exact ⟨⟨y,hy⟩, hy'⟩
    · rintro ⟨x, hx⟩
      exact (intervalMinimum_le e x.val).trans_lt hx
  rw [hEq]
  exact MeasurableSet.iUnion fun x => measurableSet_lt (ContinuousMap.measurable_eval _) measurable_const

private theorem originalBridgeRadius_eval (B : RadialWienerCoordinates) (i : Fin 3)
    {a b : ℝ≥0} (hb : b ≤ 1) (x : Icc a b) :
    shiftedBridgeRadius (originalBridgeBlock B a b) i 0 x =
       excursionRadialBridge B (x.val : ℝ) := by
  have hx : (x.val : ℝ) ∈ Icc 0 1 :=
    ⟨x.val.property, NNReal.coe_le_coe.mpr (x.property.2.trans hb)⟩
  rw [excursionRadialBridge_apply_of_mem B hx]
  change ‖(toLp 2 (fun j : Fin 3 => B j x.val - (x.val : ℝ) * B j 1 +
      if j=i then 0 else 0) : EuclideanSpace ℝ (Fin 3))‖ = _
  simp

private theorem originalBridgeMin_eq_intervalMinimum (B : RadialWienerCoordinates) (i : Fin 3)
    {a b : ℝ≥0} (hb : b ≤ 1) :
    shiftedBridgeRadiusMin (originalBridgeBlock B a b) i 0 =
      intervalMinimum (excursionRadialBridge B) a b := by
  unfold shiftedBridgeRadiusMin intervalMinimum
  congr 1
  congr 1
  funext x
  exact originalBridgeRadius_eval B i hb x

private theorem exists_rational_window_inside {l r : ℚ} (U : Set ℝ≥0) (hU : IsOpen U)
    (y : ℝ≥0) (hy : y ∈ Icc (ratTime l) (ratTime r)) (hyU : y ∈ U) :
    ∃ l' r' : ℚ, ratTime l ≤ ratTime l' ∧ ratTime r' ≤ ratTime r ∧
      y ∈ Icc (ratTime l') (ratTime r') ∧ Icc (ratTime l') (ratTime r') ⊆ U := by
  by_cases hl : y = ratTime l
  · refine ⟨l, l, le_rfl, hl ▸ hy.2, ?_, ?_⟩
    · exact ⟨hl.ge, hl.le⟩
    · intro t ht
      have ht' : t = ratTime l := le_antisymm ht.2 ht.1
      rwa [ht', ← hl]
  by_cases hr : y = ratTime r
  · refine ⟨r, r, hr ▸ hy.1, le_rfl, ?_, ?_⟩
    · exact ⟨hr.ge, hr.le⟩
    · intro t ht
      have ht' : t = ratTime r := le_antisymm ht.2 ht.1
      rwa [ht', ← hr]
  let V : Set ℝ := Real.toNNReal ⁻¹' U
  have hV : IsOpen V := hU.preimage continuous_real_toNNReal
  have hyV : (y : ℝ) ∈ V := by simpa [V] using hyU
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hV _ hyV
  have hleft : (ratTime l : ℝ) < (y : ℝ) := NNReal.coe_lt_coe.mpr (lt_of_le_of_ne hy.1 (fun h => hl h.symm))
  have hright : (y : ℝ) < (ratTime r : ℝ) := NNReal.coe_lt_coe.mpr (lt_of_le_of_ne hy.2 hr)
  obtain ⟨l', hl', hly⟩ := exists_rat_btwn (max_lt hleft (sub_lt_self _ hδ))
  obtain ⟨r', hyr, hr'⟩ := exists_rat_btwn (lt_min hright (lt_add_of_pos_right _ hδ))
  have hln : 0 ≤ (l' : ℝ) := (ratTime l).property.trans ((le_max_left _ _).trans hl'.le)
  have hrn : 0 ≤ (r' : ℝ) := y.property.trans hyr.le
  have hLc : (ratTime l' : ℝ) = (l' : ℝ) := Real.coe_toNNReal _ hln
  have hRc : (ratTime r' : ℝ) = (r' : ℝ) := Real.coe_toNNReal _ hrn
  refine ⟨l', r', ?_, ?_, ⟨?_, ?_⟩, ?_⟩
  · exact NNReal.coe_le_coe.mp (hLc.symm ▸ ((le_max_left _ _).trans hl'.le))
  · exact NNReal.coe_le_coe.mp (hRc.symm ▸ (hr'.le.trans (min_le_left _ _)))
  · exact NNReal.coe_le_coe.mp (hLc.symm ▸ hly.le)
  · exact NNReal.coe_le_coe.mp (hRc.symm ▸ hyr.le)
  · intro t ht
    have htL : (l' : ℝ) ≤ (t : ℝ) := hLc ▸ NNReal.coe_le_coe.mpr ht.1
    have htR : (t : ℝ) ≤ (r' : ℝ) := hRc ▸ NNReal.coe_le_coe.mpr ht.2
    have htBall : (t : ℝ) ∈ ball (y : ℝ) δ := by
      apply mem_ball.mpr
      rw [Real.dist_eq, abs_lt]
      constructor
      · linarith [(le_max_right _ _).trans_lt hl']
      · linarith [hr'.trans_le (min_le_right _ _)]
    have htV := hball htBall
    simpa [V] using htV


private def validWindows (p q b c : ℚ) : Prop :=
  ratTime p ≤ ratTime q ∧ ratTime q < ratTime b ∧ ratTime b ≤ ratTime c ∧ ratTime c < 1

private def signChoice (s : Bool) : ℝ := if s then 1 else -1
private def positiveMargin (n : ℕ) : ℝ := ((n : ℝ)+1)⁻¹

private theorem ae_distinct_signed_rational_window_minima :
    ∀ᵐ B ∂radialWienerCoordinatesLaw, ∀ (p q b c : ℚ) (i : Fin 3) (s : Bool) (n : ℕ),
      validWindows p q b c →
      (∀ x : Icc (ratTime b) (ratTime c),
        positiveMargin n ≤ signChoice s * originalBridgeBlock B (ratTime b) (ratTime c) i x) →
      intervalMinimum (excursionRadialBridge B) (ratTime b) (ratTime c) ≠
      intervalMinimum (excursionRadialBridge B) (ratTime p) (ratTime q) := by
  apply ae_all_iff.mpr
  intro p
  apply ae_all_iff.mpr
  intro q
  apply ae_all_iff.mpr
  intro b
  apply ae_all_iff.mpr
  intro c
  apply ae_all_iff.mpr
  intro i
  apply ae_all_iff.mpr
  intro s
  apply ae_all_iff.mpr
  intro n
  by_cases h : validWindows p q b c
  · obtain ⟨h₁,h₂,h₃,h₄⟩ := h
    obtain ⟨a, ha₁, ha₂⟩ := exists_between h₂
    obtain ⟨d, hd₁, hd₂⟩ := exists_between h₄
    have hσ : signChoice s = 1 ∨ signChoice s = -1 := by cases s <;> simp [signChoice]
    have hn : 0 < positiveMargin n := by unfold positiveMargin; positivity
    have hAE := ae_original_bridge_minima_ne_of_sign i (ratTime p) (ratTime q) a
      (ratTime b) (ratTime c) d h₁ ha₁.le ha₂ h₃ hd₁ hd₂.le
      (signChoice s) hσ (positiveMargin n) hn
    have hq : ratTime q ≤ 1 := (h₂.trans_le (h₃.trans h₄.le)).le
    filter_upwards [hAE] with B hB
    intro _
    simpa only [originalBridgeMin_eq_intervalMinimum B i h₄.le,
      originalBridgeMin_eq_intervalMinimum B i hq] using hB
  · exact ae_of_all _ (fun _ hh => (h hh).elim)

private def distinctRationalWindowMinima (e : Excursion) : Prop :=
  ∀ p q b c : ℚ, validWindows p q b c →
    intervalMinimum e (ratTime b) (ratTime c) ≠ intervalMinimum e (ratTime p) (ratTime q)

private theorem measurableSet_distinctRationalWindowMinima :
    MeasurableSet {e | distinctRationalWindowMinima e} := by
  have h (p q b c : ℚ) : MeasurableSet {e : Excursion | validWindows p q b c →
      intervalMinimum e (ratTime b) (ratTime c) ≠ intervalMinimum e (ratTime p) (ratTime q)} := by
    by_cases hv : validWindows p q b c
    · have h₁ := measurable_intervalMinimum (ratTime p) (ratTime q) hv.1
      have h₂ := measurable_intervalMinimum (ratTime b) (ratTime c) hv.2.2.1
      simpa only [hv, true_implies, compl_ofPred] using (measurableSet_eq_fun h₂ h₁).compl
    · simp [hv]
  have heq : {e | distinctRationalWindowMinima e} = ⋂ p : ℚ, ⋂ q : ℚ, ⋂ b : ℚ, ⋂ c : ℚ,
      {e : Excursion | validWindows p q b c →
        intervalMinimum e (ratTime b) (ratTime c) ≠ intervalMinimum e (ratTime p) (ratTime q)} := by
    ext e
    simp [distinctRationalWindowMinima]
  rw [heq]
  exact MeasurableSet.iInter fun p =>
    MeasurableSet.iInter fun q => MeasurableSet.iInter fun b => MeasurableSet.iInter fun c => h p q b c

private theorem ae_distinctRationalWindowMinima :
    ∀ᵐ e ∂excursionMeasure, distinctRationalWindowMinima e := by
  change ∀ᵐ e ∂radialWienerCoordinatesLaw.map excursionRadialBridge, distinctRationalWindowMinima e
  refine (ae_map_iff measurable_excursionRadialBridge.aemeasurable
    measurableSet_distinctRationalWindowMinima).mpr ?_
  have hPos : ∀ᵐ B ∂radialWienerCoordinatesLaw,
      ∀ x ∈ Ioo (0 : ℝ) 1, 0 < excursionRadialBridge B x :=
    ae_of_ae_map measurable_excursionRadialBridge.aemeasurable
      ae_positive_interior_normalizedExcursion
  filter_upwards [ae_distinct_signed_rational_window_minima, hPos] with B hPair hPositive
  intro p q b c hvalid hEqual
  let e := excursionRadialBridge B
  obtain ⟨y, hy⟩ := intervalMinimum_attains e hvalid.2.2.1
  have hbpos : 0 < ratTime b := zero_le.trans_lt hvalid.2.1
  have hyPos : 0 < e (y.val : ℝ) :=
    hPositive _ ⟨NNReal.coe_lt_coe.mpr (hbpos.trans_le y.property.1),
      NNReal.coe_lt_coe.mpr (y.property.2.trans_lt hvalid.2.2.2)⟩
  obtain ⟨i, hi⟩ : ∃ i : Fin 3, unitBridgeCoordinate y.val (B i) ≠ 0 := by
    by_contra! hzero
    have hV : (fun i : Fin 3 => unitBridgeCoordinate y.val (B i)) = 0 := funext hzero
    have hRadius := originalBridgeRadius_eval B (0 : Fin 3) hvalid.2.2.2.le y
    change ‖(toLp 2 (fun i : Fin 3 => unitBridgeCoordinate y.val (B i) +
      if i=0 then 0 else 0) : EuclideanSpace ℝ (Fin 3))‖ = e (y.val : ℝ) at hRadius
    simp only [ite_self, add_zero] at hRadius
    rw [hV, toLp_zero, norm_zero] at hRadius
    exact hyPos.ne' hRadius.symm
  let z := unitBridgeCoordinate y.val (B i)
  let s := decide (0 < z)
  have hz : 0 < signChoice s * z := by
    by_cases hz : 0 < z
    · simp [signChoice, s, hz]
    · have hneg : z < 0 := lt_of_le_of_ne (le_of_not_gt hz) hi
      simp [signChoice, s, hz, hneg]
  obtain ⟨n, hn⟩ := exists_nat_gt (signChoice s * z)⁻¹
  have hsmall : positiveMargin n < signChoice s * z := by
    unfold positiveMargin
    rw [← one_div]
    apply (div_lt_iff₀ (by positivity)).mpr
    have hA : (signChoice s * z)⁻¹ < (n : ℝ) + 1 := by linarith
    have h := mul_lt_mul_of_pos_left hA hz
    rwa [mul_inv_cancel₀ hz.ne'] at h
  let U : Set ℝ≥0 := {x | positiveMargin n < signChoice s * unitBridgeCoordinate x (B i)}
  have hU : IsOpen U := isOpen_lt continuous_const (by unfold unitBridgeCoordinate; fun_prop)
  obtain ⟨b', c', hb', hc', hy', hSub⟩ :=
    exists_rational_window_inside (l := b) (r := c) U hU y.val y.property hsmall
  have hvalid' : validWindows p q b' c' :=
    ⟨hvalid.1, hvalid.2.1.trans_le hb', hy'.1.trans hy'.2, hc'.trans_lt hvalid.2.2.2⟩
  have hSign (x : Icc (ratTime b') (ratTime c')) :
      positiveMargin n ≤ signChoice s * originalBridgeBlock B (ratTime b') (ratTime c') i x := by
    have h := hSub x.property
    exact h.le
  have hmin : intervalMinimum e (ratTime b') (ratTime c') =
      intervalMinimum e (ratTime b) (ratTime c) := by
    apply le_antisymm ((intervalMinimum_le e ⟨y.val,hy'⟩).trans_eq hy)
    obtain ⟨t, ht⟩ := intervalMinimum_attains e hvalid'.2.2.1
    calc
      _ ≤ e (t.val : ℝ) :=
        intervalMinimum_le e ⟨t.val, ⟨hb'.trans t.property.1, t.property.2.trans hc'⟩⟩
      _ = _ := ht
  exact hPair p q b' c' i s n hvalid' hSign (hmin.trans hEqual)

private theorem exists_local_min_rational_window (e : Excursion) (x : I)
    (hx : IsLocalMin (fun t : I => e t) x) {l r : ℝ}
    (h₀ : 0 ≤ l) (h₁ : r ≤ 1) (hl : l < (x : ℝ)) (hr : (x : ℝ) < r) :
    ∃ p q : ℚ, l < (ratTime p : ℝ) ∧ (ratTime q : ℝ) < r ∧
      ratTime p ≤ ratTime q ∧ intervalMinimum e (ratTime p) (ratTime q) = e x := by
  obtain ⟨δ, hδ, hBall⟩ := Metric.eventually_nhds_iff.mp hx
  obtain ⟨p, hp, hpx⟩ := exists_rat_btwn (max_lt hl (sub_lt_self _ hδ))
  obtain ⟨q, hxq, hq⟩ := exists_rat_btwn (lt_min hr (lt_add_of_pos_right _ hδ))
  have hpl := (le_max_left l ((x : ℝ)-δ)).trans_lt hp
  have hqr := hq.trans_le (min_le_left r ((x : ℝ)+δ))
  have hp0 : 0 ≤ (p : ℝ) := h₀.trans hpl.le
  have hcp : (ratTime p : ℝ) = (p : ℝ) := Real.coe_toNNReal _ hp0
  have hcq : (ratTime q : ℝ) = (q : ℝ) :=
    Real.coe_toNNReal _ (x.property.1.trans hxq.le)
  refine ⟨p, q, hcp.symm ▸ hpl, hcq.symm ▸ hqr, ?_, ?_⟩
  · exact NNReal.coe_le_coe.mp (hcp.symm ▸ hcq.symm ▸ hpx.le.trans hxq.le)
  let X : ℝ≥0 := ⟨x.val, x.property.1⟩
  have hxI : X ∈ Icc (ratTime p) (ratTime q) :=
    ⟨NNReal.coe_le_coe.mp (hcp.symm ▸ hpx.le), NNReal.coe_le_coe.mp (hcq.symm ▸ hxq.le)⟩
  change intervalMinimum e (ratTime p) (ratTime q) = e (X : ℝ)
  apply intervalMinimum_eq_of_min_on e ⟨X,hxI⟩
  intro y
  have hyL : (p : ℝ) ≤ (y.val : ℝ) := hcp ▸ NNReal.coe_le_coe.mpr y.property.1
  have hyR : (y.val : ℝ) ≤ (q : ℝ) := hcq ▸ NNReal.coe_le_coe.mpr y.property.2
  let Y : I := ⟨y.val, y.val.property, hyR.trans (hqr.le.trans h₁)⟩
  change e x ≤ e Y
  apply hBall
  change dist (y.val : ℝ) (x : ℝ) < δ
  rw [Real.dist_eq, abs_lt]
  constructor
  · linarith [(le_max_right l ((x : ℝ)-δ)).trans_lt hp]
  · linarith [hq.trans_le (min_le_right r ((x : ℝ)+δ))]

private theorem local_minima_unequal_of_lt {e : Excursion} (hWindows : distinctRationalWindowMinima e)
    {i j : I} (hi : i ∈ Ioo (0:I) 1) (hj : j ∈ Ioo (0:I) 1) (hij : i < j)
    (hmi : IsLocalMin (fun t : I => e t) i) (hmj : IsLocalMin (fun t : I => e t) j) :
    e i ≠ e j := by
  let r : ℝ := ((i : ℝ)+(j : ℝ))/2
  have hlt : (i : ℝ) < (j : ℝ) := hij
  have hl : (i : ℝ) < r := by dsimp [r]; linarith
  have hr : r < (j : ℝ) := by dsimp [r]; linarith
  obtain ⟨p, q, _, hq, hpq, hIq⟩ :=
    exists_local_min_rational_window e i hmi (l := 0) (r := r) le_rfl
      (hr.le.trans j.property.2) hi.1 hl
  obtain ⟨b, c, hb, hc, hbc, hJc⟩ :=
    exists_local_min_rational_window e j hmj (l := r) (r := 1) (i.property.1.trans hl.le)
      le_rfl hr hj.2
  have hw : validWindows p q b c :=
    ⟨hpq, NNReal.coe_lt_coe.mp (hq.trans hb), hbc, NNReal.coe_lt_coe.mp hc⟩
  have hne := hWindows p q b c hw
  rwa [hJc, hIq, ne_comm] at hne

/-- Distinct interior local minima of the same canonical normalized excursion
have different values. -/
theorem ae_distinct_interior_local_minima_normalizedExcursion :
    ∀ᵐ e ∂excursionMeasure,
      ∀ i j : I, i ∈ Ioo (0:I) 1 → j ∈ Ioo (0:I) 1 → i ≠ j →
      IsLocalMin (fun t : I => e t) i → IsLocalMin (fun t : I => e t) j → e i ≠ e j := by
  filter_upwards [ae_distinctRationalWindowMinima] with e hWindows
  intro i j hi hj hn hmi hmj
  rcases lt_or_gt_of_ne hn with hij | hji
  · exact local_minima_unequal_of_lt hWindows hi hj hij hmi hmj
  · exact (local_minima_unequal_of_lt hWindows hj hi hji hmj hmi).symm

/-- The exact interior path condition used by the published Brownian-plane
and Brownian-sphere comparison, on its original normalized excursion law. -/
theorem ae_original_normalizedExcursion_interior :
    ∀ᵐ e ∂normalizedExcursionRadialBridgeLaw.toMeasure,
      (∀ x ∈ Ioo (0:I) 1, 0 < e x) ∧
      (∀ i j : I, i ∈ Ioo (0:I) 1 → j ∈ Ioo (0:I) 1 → i ≠ j →
        IsLocalMin (fun t : I => e t) i → IsLocalMin (fun t : I => e t) j → e i ≠ e j) := by
  filter_upwards [ae_positive_interior_normalizedExcursion,
    ae_distinct_interior_local_minima_normalizedExcursion] with e hPos hLocal
  exact ⟨fun x hx => hPos x ⟨hx.1, hx.2⟩, hLocal⟩

end WP.V5.Brownian.TangentCoding
