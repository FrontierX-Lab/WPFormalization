import Papers.WP.Proof.Analysis.Painleve.CCH.Note9BranchOrientation

/-! Genuine cumulative integrals on the same long based Note9 loop, with explicit reversal. -/
noncomputable section
namespace WP.Analysis.PainleveOriginalContour
open Complex Set Filter Metric MeasureTheory PainleveNativeNote9Graph PainleveNote9FullDomain
open scoped Topology

/-- This is the walked prefix and the current piece, not the old two-piece partial. -/
def longPiecePartial (F : Fin 7 → ℝ → ℂ) (i : Fin 7) (p : ℝ) : ℂ :=
  (∑ j : Fin 7, if j < i then ∫ x : ℝ in (0 : ℝ)..1, F j x else 0) +
    ∫ x : ℝ in (0 : ℝ)..p, F i x

def negativeStaticForm (reciprocal : Bool) (i : Fin 7) (s : ℂ) (p : ℝ) : ℂ :=
  if reciprocal then negativePieceVelocity i p / negativePieceRoot i s p
  else negativePieceRoot i s p * negativePieceVelocity i p

def positiveStaticForm (reciprocal : Bool) (i : Fin 7) (s : ℂ) (p : ℝ) : ℂ :=
  if reciprocal then positivePieceVelocity i p / positivePieceRoot i s p
  else positivePieceRoot i s p * positivePieceVelocity i p

def negativeLongPartial (reciprocal : Bool) (s : ℂ) : Fin 7 → ℝ → ℂ :=
  longPiecePartial (fun i p ↦ negativeStaticForm reciprocal i s p)

def positiveLongPartial (reciprocal : Bool) (s : ℂ) : Fin 7 → ℝ → ℂ :=
  longPiecePartial (fun i p ↦ positiveStaticForm reciprocal i s p)

lemma positiveStaticForm_reverse (b : Bool) (i : Fin 7) (s : ℂ) (p : ℝ) :
    positiveStaticForm b i s p = negativeStaticForm b i.rev s (1 - p) := by
  cases b <;> simp [positiveStaticForm, negativeStaticForm, positive_negative_root,
    positive_negative_velocity]

lemma negativeStaticForm_continuous (b : Bool) (i : Fin 7) {s : ℂ}
    (hs : s ∈ note9FullDomain) : ContinuousOn (negativeStaticForm b i s) (Icc (0 : ℝ) 1) := by
  have hv : Continuous (negativePieceVelocity i) := fullPieceVelocity_continuous _
  cases b
  · exact (negativePieceRoot_continuous i hs).mul hv.continuousOn
  · exact hv.continuousOn.div (negativePieceRoot_continuous i hs)
      (fun _ hp ↦ negativePieceRoot_nonzero i hs hp)

lemma longPiecePartial_continuous {F : Fin 7 → ℝ → ℂ}
    (hF : ∀ i, ContinuousOn (F i) (Icc (0 : ℝ) 1)) (i : Fin 7) :
    ContinuousOn (longPiecePartial F i) (Icc (0 : ℝ) 1) := by
  have hi : IntervalIntegrable (F i) volume 0 1 :=
    ContinuousOn.intervalIntegrable_of_Icc (by norm_num : (0 : ℝ) ≤ 1) (hF i)
  have hc := intervalIntegral.continuousOn_primitive_interval' hi
    (show (0 : ℝ) ∈ Set.uIcc 0 1 by norm_num)
  have hc' : ContinuousOn (fun p : ℝ ↦ ∫ x : ℝ in (0 : ℝ)..p, F i x) (Icc 0 1) := by
    simpa only [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] using hc
  exact continuousOn_const.add hc'

lemma longPiecePartial_hasDerivAt {F : Fin 7 → ℝ → ℂ}
    (hF : ∀ i, ContinuousOn (F i) (Icc (0 : ℝ) 1)) (i : Fin 7)
    {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (longPiecePartial F i) (F i p) p := by
  have hi : IntervalIntegrable (F i) volume 0 p :=
    ContinuousOn.intervalIntegrable_of_Icc hp.1.le
      ((hF i).mono (Icc_subset_Icc le_rfl hp.2.le))
  have hm : StronglyMeasurableAtFilter (F i) (𝓝 p) volume :=
    ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo
    ((hF i).mono Ioo_subset_Icc_self) p hp
  have hc := (hF i).continuousAt (Icc_mem_nhds hp.1 hp.2)
  exact (intervalIntegral.integral_hasDerivAt_right hi hm hc).const_add _

lemma longPiecePartial_base (F : Fin 7 → ℝ → ℂ) : longPiecePartial F 0 0 = 0 := by
  simp [longPiecePartial]

lemma longPiecePartial_join (F : Fin 7 → ℝ → ℂ) (i : Fin 6) :
    longPiecePartial F i.castSucc 1 = longPiecePartial F i.succ 0 := by
  fin_cases i <;> norm_num [longPiecePartial, Fin.sum_univ_succ] <;> ring

lemma longPiecePartial_end (F : Fin 7 → ℝ → ℂ) :
    longPiecePartial F 6 1 = ∑ i : Fin 7, ∫ p : ℝ in (0 : ℝ)..1, F i p := by
  norm_num [longPiecePartial, Fin.sum_univ_succ]
  ring

/-- A true complementary-prefix identity from real substitution and seven-piece sums. -/
lemma longPiecePartial_reverse {F : Fin 7 → ℝ → ℂ}
    (hF : ∀ i, ContinuousOn (F i) (Icc (0 : ℝ) 1)) (i : Fin 7)
    {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) :
    longPiecePartial (fun j x ↦ F j.rev (1 - x)) i p =
      (∑ j : Fin 7, ∫ x : ℝ in (0 : ℝ)..1, F j x) -
        longPiecePartial F i.rev (1 - p) := by
  have hr (j : Fin 7) : (∫ x : ℝ in (0 : ℝ)..p, F j (1 - x)) =
      (∫ x : ℝ in (0 : ℝ)..1, F j x) - ∫ x : ℝ in (0 : ℝ)..(1 - p), F j x := by
    rw [intervalIntegral.integral_comp_sub_left (F j) 1, sub_zero]
    symm
    apply intervalIntegral.integral_interval_sub_left
    · exact ContinuousOn.intervalIntegrable_of_Icc (by norm_num) (hF j)
    · exact ContinuousOn.intervalIntegrable_of_Icc (by linarith [hp.2] : 0 ≤ 1 - p)
        ((hF j).mono (Icc_subset_Icc le_rfl (by linarith [hp.1] : 1 - p ≤ 1)))
  have hfull (j : Fin 7) : (∫ x : ℝ in (0 : ℝ)..1, F j (1 - x)) =
      ∫ x : ℝ in (0 : ℝ)..1, F j x := by
    rw [intervalIntegral.integral_comp_sub_left (F j) 1]
    norm_num
  simp only [longPiecePartial, hfull, hr]
  fin_cases i <;> norm_num [Fin.sum_univ_succ, Fin.rev] <;> ring

/-- The indices and fractions encode the actual time transformation t maps to7-t. -/
lemma long_reverse_time (i : Fin 7) (p : ℝ) :
    (i.rev.val : ℝ) + (1 - p) = 7 - ((i.val : ℝ) + p) := by
  have hh : (i.val : ℝ) + i.rev.val = 6 := by exact_mod_cast i.add_rev_cast
  linarith

lemma negativeLongPartial_continuous (b : Bool) (i : Fin 7) {s : ℂ}
    (hs : s ∈ note9FullDomain) : ContinuousOn (negativeLongPartial b s i) (Icc (0 : ℝ) 1) :=
  longPiecePartial_continuous (fun j ↦ negativeStaticForm_continuous b j hs) i

lemma negativeLongPartial_hasDerivAt (b : Bool) (i : Fin 7) {s : ℂ}
    (hs : s ∈ note9FullDomain) {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (negativeLongPartial b s i) (negativeStaticForm b i s p) p :=
  longPiecePartial_hasDerivAt (fun j ↦ negativeStaticForm_continuous b j hs) i hp

lemma negativeLongPartial_end (b : Bool) (s : ℂ) : negativeLongPartial b s 6 1 =
    if b then nativeNote9CWReciprocalPeriod s else nativeNote9CWPeriod s := by
  rw [negativeLongPartial, longPiecePartial_end]
  cases b
  · exact negative_period_eq s
  · exact negative_reciprocal_eq s

/-- Same long Note9 loop; no partial is identified with the old short lower-contour path. -/
theorem positiveLongPartial_reverse (b : Bool) {s : ℂ} (hs : s ∈ note9FullDomain)
    (i : Fin 7) {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) :
    positiveLongPartial b s i p =
      (if b then nativeNote9CWReciprocalPeriod s else nativeNote9CWPeriod s) -
        negativeLongPartial b s i.rev (1 - p) := by
  have he : (fun j x ↦ positiveStaticForm b j s x) =
      fun j x ↦ negativeStaticForm b j.rev s (1 - x) := by
    funext j x
    exact positiveStaticForm_reverse b j s x
  rw [positiveLongPartial, he, longPiecePartial_reverse
    (fun j ↦ negativeStaticForm_continuous b j hs) i hp]
  rw [← negativeLongPartial_end b s, negativeLongPartial, longPiecePartial_end]

lemma positiveStaticForm_continuous (b : Bool) (i : Fin 7) {s : ℂ}
    (hs : s ∈ note9FullDomain) : ContinuousOn (positiveStaticForm b i s) (Icc (0 : ℝ) 1) := by
  have hc := (negativeStaticForm_continuous b i.rev hs).comp
    (show ContinuousOn (fun p : ℝ ↦ 1 - p) (Icc (0 : ℝ) 1) by fun_prop)
    (show MapsTo (fun p : ℝ ↦ 1 - p) (Icc 0 1) (Icc 0 1) by
      intro p hp
      constructor <;> linarith [hp.1, hp.2])
  change ContinuousOn (fun p ↦ negativeStaticForm b i.rev s (1 - p)) (Icc (0 : ℝ) 1) at hc
  have he : (fun p ↦ negativeStaticForm b i.rev s (1 - p)) = positiveStaticForm b i s := by
    funext p
    exact (positiveStaticForm_reverse b i s p).symm
  rwa [he] at hc

lemma positiveLongPartial_continuous (b : Bool) (i : Fin 7) {s : ℂ}
    (hs : s ∈ note9FullDomain) : ContinuousOn (positiveLongPartial b s i) (Icc (0 : ℝ) 1) :=
  longPiecePartial_continuous (fun j ↦ positiveStaticForm_continuous b j hs) i

lemma positiveLongPartial_hasDerivAt (b : Bool) (i : Fin 7) {s : ℂ}
    (hs : s ∈ note9FullDomain) {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (positiveLongPartial b s i) (positiveStaticForm b i s p) p :=
  longPiecePartial_hasDerivAt (fun j ↦ positiveStaticForm_continuous b j hs) i hp

lemma positiveLongPartial_end (b : Bool) (s : ℂ) : positiveLongPartial b s 6 1 =
    if b then nativeNote9CWReciprocalPeriod s else nativeNote9CWPeriod s := by
  rw [positiveLongPartial, longPiecePartial_end]
  cases b
  · exact positiveNote9Period_eq s
  · exact positiveNote9ReciprocalPeriod_eq s

lemma long_time_covered {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 7) :
    ∃ (i : Fin 7) (p : ℝ), p ∈ Icc (0 : ℝ) 1 ∧ t = i.val + p := by
  by_cases h0 : t ≤ 1
  · refine ⟨0, t - 0, ?_, ?_⟩
    · norm_num
      constructor <;> linarith [ht.1]
    · norm_num
  by_cases h1 : t ≤ 2
  · refine ⟨1, t - 1, ?_, ?_⟩
    · norm_num
      constructor <;> linarith [ht.1]
    · norm_num
  by_cases h2 : t ≤ 3
  · refine ⟨2, t - 2, ?_, ?_⟩
    · norm_num
      constructor <;> linarith [ht.1]
    · norm_num
  by_cases h3 : t ≤ 4
  · refine ⟨3, t - 3, ?_, ?_⟩
    · norm_num
      constructor <;> linarith [ht.1]
    · norm_num
  by_cases h4 : t ≤ 5
  · refine ⟨4, t - 4, ?_, ?_⟩
    · norm_num
      constructor <;> linarith [ht.1]
    · norm_num
  by_cases h5 : t ≤ 6
  · refine ⟨5, t - 5, ?_, ?_⟩
    · norm_num
      constructor <;> linarith [ht.1]
    · norm_num
  refine ⟨6, t - 6, ?_, ?_⟩
  · norm_num
    constructor <;> linarith [ht.2]
  · norm_num

/-- Every real time0≤t≤7 has an actual piece chart; all charts obey the proved reversal. -/
theorem positiveLongPartial_reverse_all_times (b : Bool) {s : ℂ} (hs : s ∈ note9FullDomain)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 7) :
    ∃ (i : Fin 7) (p : ℝ), p ∈ Icc (0 : ℝ) 1 ∧ t = i.val + p ∧
      7 - t = i.rev.val + (1 - p) ∧ positiveLongPartial b s i p =
        (if b then nativeNote9CWReciprocalPeriod s else nativeNote9CWPeriod s) -
          negativeLongPartial b s i.rev (1 - p) := by
  obtain ⟨i, p, hp, he⟩ := long_time_covered ht
  exact ⟨i, p, hp, he, by rw [he]; exact (long_reverse_time i p).symm,
    positiveLongPartial_reverse b hs i hp⟩

lemma negativeLongPartial_local_normalization {s : ℂ}
    (hs : s ∈ PainleveActualFrobenius.actualFrobeniusDomain) :
    negativeLongPartial false s 6 1 =
      2 * PainleveActualFrobenius.actualFrobeniusA * PainleveActualFrobenius.actualFrobeniusF0 s +
        2 * PainleveActualFrobenius.actualFrobeniusB *
          PainleveActualFrobenius.actualFrobeniusF1 s := by
  rw [negativeLongPartial_end]
  exact positiveNote9Period_eq s ▸ positiveNote9Period_local_normal_form hs

lemma nativeNote9CWPeriod_zero_limit :
    Tendsto nativeNote9CWPeriod (𝓝[PainleveNativeLowerContour.lowerContourDomain] (0 : ℂ))
      (𝓝 (-24 / 5 : ℂ)) := by
  have hh := PainleveNativeLowerContour.nativeLowerContourPeriod_zero_limit_value
  have he : ∀ᶠ s : ℂ in 𝓝[PainleveNativeLowerContour.lowerContourDomain] (0 : ℂ),
      PainleveNativeLowerContour.nativeLowerContourPeriod s = nativeNote9CWPeriod s := by
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact (nativeNote9CWPeriod_eq hs).symm
  exact hh.congr' he

lemma negativeCCWPeriod_zero_limit :
    Tendsto negativeCCWPeriod (𝓝[PainleveNativeLowerContour.lowerContourDomain] (0 : ℂ))
      (𝓝 (24 / 5 : ℂ)) := by
  have hh := nativeNote9CWPeriod_zero_limit.neg
  have he : negativeCCWPeriod = (fun s ↦ -nativeNote9CWPeriod s) :=
    funext negativeCCW_period_eq
  rw [he]
  simpa only [neg_div, neg_neg] using hh

lemma flippedCWPeriod_zero_limit :
    Tendsto flippedCWPeriod (𝓝[PainleveNativeLowerContour.lowerContourDomain] (0 : ℂ))
      (𝓝 (24 / 5 : ℂ)) := by
  have hh := nativeNote9CWPeriod_zero_limit.neg
  have he : flippedCWPeriod = (fun s ↦ -nativeNote9CWPeriod s) := funext flippedCW_period_eq
  rw [he]
  simpa only [neg_div, neg_neg] using hh

/-- Only these concrete same-trace static signs are ruled out; no arbitrary cycle is identified. -/
lemma wrong_static_signs_not_normalized :
    ¬Tendsto negativeCCWPeriod (𝓝[PainleveNativeLowerContour.lowerContourDomain] (0 : ℂ))
      (𝓝 (-24 / 5 : ℂ)) ∧
    ¬Tendsto flippedCWPeriod (𝓝[PainleveNativeLowerContour.lowerContourDomain] (0 : ℂ))
      (𝓝 (-24 / 5 : ℂ)) := by
  have : NeBot (𝓝[PainleveNativeLowerContour.lowerContourDomain] (0 : ℂ)) :=
    PainleveNativeLowerContour.lowerContour_imaginary_energy_tendsto_zero.neBot
  constructor
  · intro h
    have he := tendsto_nhds_unique negativeCCWPeriod_zero_limit h
    norm_num at he
  · intro h
    have he := tendsto_nhds_unique flippedCWPeriod_zero_limit h
    norm_num at he

lemma opposite_base_sheets_ne {s : ℂ} (hs : s ∈ note9FullDomain) :
    positivePieceRoot 0 s 0 ≠ negativePieceRoot 0 s 0 := by
  intro h
  rw [positive_base_root, negative_base_root] at h
  have hz : sqrt (s - 16 / 3) = 0 := by linear_combination h / 2
  apply negativePieceRoot_nonzero 0 hs (p := 0) (by norm_num)
  rw [negative_base_root, hz, neg_zero]

end WP.Analysis.PainleveOriginalContour
