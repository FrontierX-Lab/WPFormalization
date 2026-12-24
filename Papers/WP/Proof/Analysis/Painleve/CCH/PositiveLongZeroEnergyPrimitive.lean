import Papers.WP.Proof.Analysis.Painleve.CCH.PositiveLongZeroEnergySheet
import Mathlib.Analysis.SpecialFunctions.Sqrt

noncomputable section
namespace WP.Analysis.PainleveLongPartial
open Complex Set Filter Metric MeasureTheory
open WP.Analysis.PainleveNativeElliptic WP.Analysis.PainleveNativeLowerContour
open WP.Analysis.PainleveNativeExpandedLower WP.Analysis.PainleveNativeNote9Graph
open WP.Analysis.PainleveNativeContourVariation WP.Analysis.PainleveNote9FullDomain
open WP.Analysis.PainleveOriginalContour
open scoped Topology ComplexOrder

lemma prefix_shift_ne_zero (i : Fin 4) {p : ℝ}
    (hp : p ∈ Icc (0 : ℝ) (prefixEnd i)) : prefixU i p + 3 ≠ 0 := by
  fin_cases i
  · change prefixU 0 p + 3 ≠ 0
    rw [prefixU_zero]
    intro h
    have hh := congrArg Complex.re h
    norm_num at hh
    linarith [hp.1]
  · change prefixU 1 p + 3 ≠ 0
    rw [prefixU_one]
    intro h
    have hh := expandedArc_shift_norm_lower 1 (1 - p)
    rw [h, norm_zero] at hh
    norm_num at hh
  · have hw := prefix_graph_wedge 2 (Or.inl rfl) hp
    intro h
    have hh := congrArg Complex.re h
    norm_num at hh
    linarith [hw.1, hw.2]
  · have hw := prefix_graph_wedge 3 (Or.inr rfl) hp
    intro h
    have hh := congrArg Complex.re h
    norm_num at hh
    linarith [hw.1, hw.2]

lemma zeroAux_ne_zero (i : Fin 4) {p : ℝ}
    (hp : p ∈ Icc (0 : ℝ) (prefixEnd i)) : zeroAux i p ≠ 0 := by
  intro h
  have hh := zeroAux_square i hp
  rw [h, zero_pow (by norm_num : (2 : ℕ) ≠ 0)] at hh
  exact prefix_shift_ne_zero i hp hh.symm

lemma prefixU_hasDerivAt (i : Fin 4) (p : ℝ) :
    HasDerivAt (prefixU i) (prefixVelocity i p) p :=
  positivePieceCoordinate_hasDerivAt (prefixIndex i) p

lemma zeroAux_differentiableAt (i : Fin 4) {p : ℝ}
    (hp : p ∈ Icc (0 : ℝ) (prefixEnd i)) : DifferentiableAt ℝ (zeroAux i) p := by
  fin_cases i
  · change DifferentiableAt ℝ (zeroAux 0) p
    rw [show zeroAux 0 = (fun q => -I * (Real.sqrt (1 + 2 * q) : ℂ)) by
      funext q; exact zeroAux_zero q]
    have hd : DifferentiableAt ℝ (fun q : ℝ => Real.sqrt (1 + 2 * q)) p :=
      (by fun_prop : DifferentiableAt ℝ (fun q : ℝ => 1 + 2 * q) p).sqrt
        (by linarith [hp.1])
    have ho : DifferentiableAt ℝ (fun r : ℝ => (r : ℂ)) (Real.sqrt (1 + 2 * p)) := by
      fun_prop
    exact (differentiableAt_const (-I)).mul (ho.comp p hd)
  · change DifferentiableAt ℝ (zeroAux 1) p
    rw [show zeroAux 1 = (fun q => expandedAuxRoot 1 (1 - q)) by
      funext q; exact zeroAux_one q]
    have hq : DifferentiableAt ℝ (fun q : ℝ => expandedAuxRadicand 1 (1 - q)) p := by
      unfold expandedAuxRadicand
      fun_prop
    have hs := ((Complex.differentiableAt_sqrt
      (Or.inl (expandedAuxRadicand_real_pos 1 (1 - p)))).restrictScalars ℝ).comp p hq
    have he : DifferentiableAt ℝ (fun q : ℝ =>
        exp (-((Real.pi : ℂ) * I) * ((1 - q : ℝ) : ℂ) / 2)) p := by fun_prop
    exact he.mul hs
  · change DifferentiableAt ℝ (zeroAux 2) p
    rw [show zeroAux 2 = (fun q => sqrt (prefixU 2 q + 3)) by
      funext q; exact zeroAux_two q]
    have hw := prefix_graph_wedge 2 (Or.inl rfl) hp
    have hs : prefixU 2 p + 3 ∈ slitPlane := Or.inl (by
      simp only [Complex.add_re]
      norm_num
      linarith [hw.1, hw.2])
    exact ((Complex.differentiableAt_sqrt hs).restrictScalars ℝ).comp p
      ((prefixU_hasDerivAt 2 p).differentiableAt.add_const 3)
  · change DifferentiableAt ℝ (zeroAux 3) p
    rw [show zeroAux 3 = (fun q => sqrt (prefixU 3 q + 3)) by
      funext q; exact zeroAux_three q]
    have hw := prefix_graph_wedge 3 (Or.inr rfl) hp
    have hs : prefixU 3 p + 3 ∈ slitPlane := Or.inl (by
      simp only [Complex.add_re]
      norm_num
      linarith [hw.1, hw.2])
    exact ((Complex.differentiableAt_sqrt hs).restrictScalars ℝ).comp p
      ((prefixU_hasDerivAt 3 p).differentiableAt.add_const 3)

lemma zeroAux_hasDerivAt (i : Fin 4) {p : ℝ}
    (hp : p ∈ Icc (0 : ℝ) (prefixEnd i)) :
    HasDerivAt (zeroAux i) (prefixVelocity i p / (2 * zeroAux i p)) p := by
  have hd := (zeroAux_differentiableAt i hp).hasDerivAt
  have hs : (fun q => zeroAux i q ^ 2) =ᶠ[𝓝 p] fun q => prefixU i q + 3 := by
    have ht : ∀ᶠ q : ℝ in 𝓝 p, 0 < 1 + 2 * q :=
      (by fun_prop : Continuous (fun q : ℝ => 1 + 2 * q)).continuousAt.eventually
        (isOpen_Ioi.mem_nhds (by linarith [hp.1] : 0 < 1 + 2 * p))
    exact ht.mono fun q hq => zeroAux_square_of_pos i hq
  have he := (hd.pow 2).unique
    (((prefixU_hasDerivAt i p).add_const 3).congr_of_eventuallyEq hs)
  apply hd.congr_deriv
  apply (eq_div_iff (mul_ne_zero (by norm_num) (zeroAux_ne_zero i hp))).mpr
  simpa only [Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_assoc, mul_left_comm, mul_comm] using he

def prefixPrimitive (i : Fin 4) (p : ℝ) : ℂ :=
  lowerDegeneratePrimitive (prefixU i p) (zeroAux i p)

lemma prefixPrimitive_hasDerivAt (i : Fin 4) {p : ℝ}
    (hp : p ∈ Icc (0 : ℝ) (prefixEnd i)) :
    HasDerivAt (prefixPrimitive i) (prefixR i 0 p * prefixVelocity i p) p := by
  rw [prefix_root_zero i hp]
  exact lowerDegeneratePrimitive_hasDerivAt (prefixU_hasDerivAt i p)
    (zeroAux_hasDerivAt i hp) (zeroAux_square i hp) (zeroAux_ne_zero i hp)

lemma prefixPrimitive_continuousOn (i : Fin 4) :
    ContinuousOn (prefixPrimitive i) (Icc (0 : ℝ) (prefixEnd i)) :=
  fun _ hp => (prefixPrimitive_hasDerivAt i hp).continuousAt.continuousWithinAt

lemma zeroAux_join_zero : zeroAux 0 1 = zeroAux 1 0 := by
  rw [zeroAux_zero, zeroAux_one]
  norm_num only [sub_zero]
  rw [expandedAuxRoot_one]
  norm_num [expandedA, contourWeight_one]

lemma zeroAux_join_one : zeroAux 1 1 = zeroAux 2 0 := by
  rw [zeroAux_one, zeroAux_two]
  norm_num only [sub_self]
  rw [expandedAuxRoot_zero, prefixU_two, sub_zero, (note9Point_endpoints 5 1).2]
  norm_num [expandedB, contourWeight_one, note9Vertex, note9X, note9Y]
  rw [Complex.sqrt_of_nonneg (by norm_num : (0 : ℂ) ≤ 9)]
  norm_num

lemma zeroAux_join_two : zeroAux 2 1 = zeroAux 3 0 := by
  rw [zeroAux_two, zeroAux_three]
  congr 2
  exact positivePieceCoordinate_join 2

lemma prefixPrimitive_join (i : Fin 3) :
    prefixPrimitive i.castSucc 1 = prefixPrimitive i.succ 0 := by
  have hu : prefixU i.castSucc 1 = prefixU i.succ 0 := by
    fin_cases i <;> exact positivePieceCoordinate_join _
  have hv : zeroAux i.castSucc 1 = zeroAux i.succ 0 := by
    fin_cases i
    · exact zeroAux_join_zero
    · exact zeroAux_join_one
    · exact zeroAux_join_two
  unfold prefixPrimitive
  rw [hu, hv]

lemma prefixPrimitive_base : prefixPrimitive 0 0 = -4 * (Real.sqrt 3 : ℂ) * I / 5 := by
  rw [prefixPrimitive, prefixU_zero, zeroAux_zero]
  norm_num [lowerDegeneratePrimitive, pow_succ]
  have hs : (Real.sqrt 3 : ℂ) ^ 2 = 3 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  have hn : (Real.sqrt 3 : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num)).ne'
  field_simp [hn]
  ring_nf
  rw [hs]
  norm_num

lemma prefixPrimitive_critical : prefixPrimitive 3 (1 / 4) = -12 / 5 := by
  rw [prefixPrimitive, zeroAux_three, prefixU_at_critical]
  norm_num [lowerDegeneratePrimitive]
  have hs : (Real.sqrt 3 : ℂ) ^ 2 = 3 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  have hn : (Real.sqrt 3 : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num)).ne'
  rw [Complex.sqrt_of_nonneg (by norm_num : (0 : ℂ) ≤ 3)]
  norm_num
  field_simp [hn]
  ring_nf
  rw [hs]
  norm_num

lemma prefixEnd_pos (i : Fin 4) : 0 < prefixEnd i := by
  unfold prefixEnd
  split_ifs <;> norm_num

lemma prefixEnd_le_one (i : Fin 4) : prefixEnd i ≤ 1 := by
  unfold prefixEnd
  split_ifs <;> norm_num

lemma prefixVelocity_continuous (i : Fin 4) : Continuous (prefixVelocity i) :=
  ((fullPieceVelocity_continuous (positivePieceIndex (prefixIndex i))).comp
    (continuous_const.sub continuous_id)).neg

lemma zero_form_continuousOn (i : Fin 4) :
    ContinuousOn (fun p => prefixR i 0 p * prefixVelocity i p)
      (Icc (0 : ℝ) (prefixEnd i)) := by
  have hu : Continuous (prefixU i) :=
    continuous_iff_continuousAt.mpr fun p => (prefixU_hasDerivAt i p).continuousAt
  have hv : ContinuousOn (zeroAux i) (Icc (0 : ℝ) (prefixEnd i)) :=
    fun p hp => (zeroAux_differentiableAt i hp).continuousAt.continuousWithinAt
  have hh := ((hu.continuousOn.mul hv).div_const (Real.sqrt 3 : ℂ)).mul
    (prefixVelocity_continuous i).continuousOn
  apply hh.congr
  intro p hp
  change prefixR i 0 p * prefixVelocity i p =
    (prefixU i p * zeroAux i p / (Real.sqrt 3 : ℂ)) * prefixVelocity i p
  rw [prefix_root_zero i hp]

lemma zero_piece_integral (i : Fin 4) {a : ℝ} (ha : a ∈ Icc (0 : ℝ) (prefixEnd i)) :
    (∫ p : ℝ in (0 : ℝ)..a, prefixR i 0 p * prefixVelocity i p) =
      prefixPrimitive i a - prefixPrimitive i 0 := by
  have hc := (zero_form_continuousOn i).mono (Icc_subset_Icc le_rfl ha.2)
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt _
    (ContinuousOn.intervalIntegrable_of_Icc ha.1 hc)
  intro p hp
  rw [Set.uIcc_of_le ha.1] at hp
  exact prefixPrimitive_hasDerivAt i ⟨hp.1, hp.2.trans ha.2⟩

lemma positiveLongPartial_critical_sum (s : ℂ) (p : ℝ) :
    positiveLongPartial false s 3 p =
      (∫ t : ℝ in (0 : ℝ)..1, prefixR 0 s t * prefixVelocity 0 t) +
      (∫ t : ℝ in (0 : ℝ)..1, prefixR 1 s t * prefixVelocity 1 t) +
      (∫ t : ℝ in (0 : ℝ)..1, prefixR 2 s t * prefixVelocity 2 t) +
      (∫ t : ℝ in (0 : ℝ)..p, prefixR 3 s t * prefixVelocity 3 t) := by
  norm_num [positiveLongPartial, longPiecePartial, Fin.sum_univ_succ, positiveStaticForm,
    prefixR, prefixVelocity, prefixIndex]
  ring

/-- Exact evaluation of the original long prefix at piece3,p=1/4, where u=0. -/
theorem positiveLongPartial_zero_critical : positiveLongPartial false 0 3 (1 / 4) =
    (-12 + 4 * (Real.sqrt 3 : ℂ) * I) / 5 := by
  rw [positiveLongPartial_critical_sum,
    zero_piece_integral 0 (by norm_num [prefixEnd]),
    zero_piece_integral 1 (by norm_num [prefixEnd]),
    zero_piece_integral 2 (by norm_num [prefixEnd]),
    zero_piece_integral 3 (by norm_num [prefixEnd])]
  have h0 := prefixPrimitive_join 0
  have h1 := prefixPrimitive_join 1
  have h2 := prefixPrimitive_join 2
  change prefixPrimitive 0 1 = prefixPrimitive 1 0 at h0
  change prefixPrimitive 1 1 = prefixPrimitive 2 0 at h1
  change prefixPrimitive 2 1 = prefixPrimitive 3 0 at h2
  rw [h0, h1, h2, prefixPrimitive_base, prefixPrimitive_critical]
  ring

end WP.Analysis.PainleveLongPartial
