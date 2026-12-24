import Papers.WP.Proof.Analysis.Painleve.CCH.NativeNote9GraphLift

/-! Actual reversegraph deformation and the same fixed radius-six lower arc.
The final CW literal is explicitly chosen, not identified with the paper's J/B branch. -/
noncomputable section
namespace WP.Analysis.PainleveNativeNote9Graph
open Complex Set Filter MeasureTheory PainleveNativeElliptic PainleveNativeLowerContour
open PainleveNativeContourVariation PainleveNativeExpandedLower
open scoped Topology

lemma note9_adjacent_coordinates (i : Fin 5) (l : ℝ) :
    note9Point i.castSucc l 1 = note9Point i.succ l 0 := by
  rw [(note9Point_endpoints i.castSucc l).2, (note9Point_endpoints i.succ l).1]
  rfl

lemma note9_adjacent_roots (i : Fin 5) (s : ℂ) (l : ℝ) :
    note9Root i.castSucc s l 1 = note9Root i.succ s l 0 := by
  unfold note9Root
  rw [note9_adjacent_coordinates]

lemma note9_outer_root_glue {s : ℂ} (hs : s ∈ lowerContourDomain) (l : ℝ) :
    note9Root 5 s l 1 = expandedArcRoot s 1 0 ∧
      expandedArcRoot s 1 1 = note9Root 0 s l 0 := by
  have hright : note9Point 5 l 1 = expandedLine 1 1 := by
    rw [(note9Point_endpoints 5 l).2, (expanded_coordinates_endpoints 1).2.1]
    norm_num [note9Vertex, note9X, note9Y, expandedB, contourWeight_one]
  have hleft : expandedLine 1 0 = note9Point 0 l 0 := by
    rw [(expanded_coordinates_endpoints 1).1, (note9Point_endpoints 0 l).1]
    norm_num [note9Vertex, note9X, note9Y, expandedA, contourWeight_one]
  constructor
  · have he : note9Root 5 s l 1 = expandedLineRoot s 1 1 :=
      congrArg (fun u => -sqrt (nativeCubic u s)) hright
    exact he.trans (expanded_join hs 1)
  · have he : expandedLineRoot s 1 0 = note9Root 0 s l 0 :=
      congrArg (fun u => -sqrt (nativeCubic u s)) hleft
    exact (expanded_closed hs 1).trans he

def note9VertexFlux (reciprocal : Bool) (s : ℂ) (l : ℝ) (i : Fin 7) : ℂ :=
  if reciprocal then (I * (expandedWeightVelocity l : ℂ) * (note9Y i : ℂ)) /
    (-sqrt (nativeCubic (note9Vertex l i) s))
  else (-sqrt (nativeCubic (note9Vertex l i) s)) *
    (I * (expandedWeightVelocity l : ℂ) * (note9Y i : ℂ))

lemma note9Flux_endpoints (reciprocal : Bool) (i : Fin 6) (s : ℂ) (l : ℝ) :
    note9Flux reciprocal i s l 1 = note9VertexFlux reciprocal s l i.succ ∧
      note9Flux reciprocal i s l 0 = note9VertexFlux reciprocal s l i.castSucc := by
  cases reciprocal <;> simp [note9Flux, note9Root, note9PointL, note9Height,
    (note9Point_endpoints i l).1, (note9Point_endpoints i l).2, note9VertexFlux]

/-- All finite joins are the same actual coordinate/root/parameter velocity. -/
lemma note9Flux_sum_zero (reciprocal : Bool) (s : ℂ) (l : ℝ) :
    ∑ i : Fin 6, (note9Flux reciprocal i s l 1 - note9Flux reciprocal i s l 0) = 0 := by
  have he1 (i : Fin 6) := (note9Flux_endpoints reciprocal i s l).1
  have he0 (i : Fin 6) := (note9Flux_endpoints reciprocal i s l).2
  simp only [he1, he0, Fin.sum_univ_succ]
  cases reciprocal <;>
    norm_num [Fin.sum_univ_zero, note9VertexFlux, note9Vertex, note9Y, note9X] <;> ring

def note9TopPeriod (reciprocal : Bool) (s : ℂ) (l : ℝ) : ℂ :=
  ∑ i : Fin 6, ∫ p : ℝ in (0 : ℝ)..1, note9Form reciprocal i s l p

theorem note9TopPeriod_constant (reciprocal : Bool) {s : ℂ}
    (hs : s ∈ lowerContourDomain) (l q : ℝ) :
    note9TopPeriod reciprocal s l = note9TopPeriod reciprocal s q :=
  actualCompactPiecesVariation_constant
    (F := fun i => note9Form reciprocal i s) (G := fun i => note9FormL reciprocal i s)
    (B := fun i => note9Flux reciprocal i s)
    (fun i => (note9Forms_continuousOn reciprocal i hs).1)
    (fun i => (note9Forms_continuousOn reciprocal i hs).2)
    (fun i x _p hp => note9Form_L_hasDerivAt reciprocal i hs x hp)
    (fun i x _p hp => note9Flux_P_hasDerivAt reciprocal i hs x hp)
    (note9Flux_sum_zero reciprocal s) l q

def note9RealForm (reciprocal : Bool) (s : ℂ) (x : ℝ) : ℂ :=
  if reciprocal then 1 / (-sqrt (nativeCubic (x : ℂ) s)) else -sqrt (nativeCubic (x : ℂ) s)

lemma note9Real_cubic_im (s : ℂ) (x : ℝ) : (nativeCubic (x : ℂ) s).im = s.im := by
  simp [nativeCubic, pow_succ, Complex.mul_re, Complex.mul_im]

lemma note9RealRoot_ne_zero {s : ℂ} (hs : s ∈ lowerContourDomain) (x : ℝ) :
    -sqrt (nativeCubic (x : ℂ) s) ≠ 0 := by
  intro he
  have hh := congrArg Complex.im (lowerSqrt_square (nativeCubic (x : ℂ) s))
  have hz : sqrt (nativeCubic (x : ℂ) s) = 0 := neg_eq_zero.mp he
  rw [hz, zero_pow (by norm_num), zero_im, note9Real_cubic_im] at hh
  linarith [hs.1]

lemma note9RealForm_continuous (reciprocal : Bool) {s : ℂ} (hs : s ∈ lowerContourDomain) :
    Continuous (note9RealForm reciprocal s) := by
  have hq : Continuous (fun x : ℝ => nativeCubic (x : ℂ) s) := by
    unfold nativeCubic
    fun_prop
  have hr : Continuous (fun x : ℝ => -sqrt (nativeCubic (x : ℂ) s)) := by
    apply Continuous.neg
    exact continuous_iff_continuousAt.mpr fun x =>
      (Complex.continuousAt_sqrt (Or.inr
        (by rw [note9Real_cubic_im]; exact hs.1.ne'))).comp hq.continuousAt
  cases reciprocal
  · exact hr
  · exact continuous_const.div hr (note9RealRoot_ne_zero hs)

lemma note9_initial_form (reciprocal : Bool) (i : Fin 6) (s : ℂ) (p : ℝ) :
    note9Form reciprocal i s 0 p =
      (note9X i.succ - note9X i.castSucc) • note9RealForm reciprocal s (note9Real i p) := by
  cases reciprocal <;> simp [note9Form, note9Root, note9Point, note9PointP,
    contourWeight_zero, note9RealForm, Complex.real_smul] <;> ring

lemma note9_initial_piece_integral (reciprocal : Bool) (i : Fin 6) (s : ℂ) :
    (∫ p : ℝ in (0 : ℝ)..1, note9Form reciprocal i s 0 p) =
      ∫ x : ℝ in (note9X i.castSucc)..(note9X i.succ), note9RealForm reciprocal s x := by
  rw [show (fun p : ℝ => note9Form reciprocal i s 0 p) =
      (fun p : ℝ => (note9X i.succ - note9X i.castSucc) •
        note9RealForm reciprocal s ((note9X i.succ - note9X i.castSucc) * p +
          note9X i.castSucc)) by
    funext p
    rw [note9_initial_form]
    congr 2
    unfold note9Real
    ring]
  rw [intervalIntegral.integral_smul]
  simpa only [mul_zero, zero_add, mul_one, sub_add_cancel] using
    intervalIntegral.smul_integral_comp_mul_add (f := note9RealForm reciprocal s)
      (a := (0 : ℝ)) (b := 1) (note9X i.succ - note9X i.castSucc) (note9X i.castSucc)

lemma note9_initial_top_integral (reciprocal : Bool) {s : ℂ} (hs : s ∈ lowerContourDomain) :
    note9TopPeriod reciprocal s 0 = ∫ x : ℝ in (-6 : ℝ)..6, note9RealForm reciprocal s x := by
  have hf := note9RealForm_continuous reciprocal hs
  have h1 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hf.intervalIntegrable (-6) (-4)) (hf.intervalIntegrable (-4) (-3))
  have h2 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hf.intervalIntegrable (-6) (-3)) (hf.intervalIntegrable (-3) (-7 / 3))
  have h3 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hf.intervalIntegrable (-6) (-7 / 3)) (hf.intervalIntegrable (-7 / 3) (-1))
  have h4 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hf.intervalIntegrable (-6) (-1)) (hf.intervalIntegrable (-1) (1 / 3))
  have h5 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hf.intervalIntegrable (-6) (1 / 3)) (hf.intervalIntegrable (1 / 3) 6)
  simp only [note9TopPeriod, note9_initial_piece_integral, Fin.sum_univ_succ]
  norm_num [note9X]
  norm_num at h1 h2 h3 h4 h5
  linear_combination h1 + h2 + h3 + h4 + h5

lemma expanded_terminal_line_integral (reciprocal : Bool) (s : ℂ) :
    (∫ p : ℝ in (0 : ℝ)..1, expandedForm reciprocal false s 1 p) =
      ∫ x : ℝ in (-6 : ℝ)..6, note9RealForm reciprocal s x := by
  have hu (p : ℝ) : expandedLine 1 p = ((12 * p - 6 : ℝ) : ℂ) := by
    rw [(expanded_terminal_coordinates p).1]
    push_cast
    ring
  have he (p : ℝ) : expandedForm reciprocal false s 1 p =
      (12 : ℝ) • note9RealForm reciprocal s (12 * p - 6) := by
    cases reciprocal <;> simp only [expandedForm, expandedRoot, Bool.false_eq_true,
      ite_false, ite_true, expandedLineRoot] <;> rw [hu] <;>
        norm_num [expandedPieceP, expandedA, expandedB, contourWeight_one,
          note9RealForm, Complex.real_smul] <;> ring
  rw [show (fun p : ℝ => expandedForm reciprocal false s 1 p) =
    (fun p : ℝ => (12 : ℝ) • note9RealForm reciprocal s (12 * p + -6)) by
      funext p; simpa only [sub_eq_add_neg] using he p, intervalIntegral.integral_smul]
  simpa only [mul_zero, zero_add, mul_one, show (12 + -6 : ℝ) = 6 by norm_num] using
    intervalIntegral.smul_integral_comp_mul_add (f := note9RealForm reciprocal s)
      (a := (0 : ℝ)) (b := 1) (12 : ℝ) (-6 : ℝ)

def note9FullPeriod (reciprocal : Bool) (s : ℂ) (l : ℝ) : ℂ :=
  note9TopPeriod reciprocal s l +
    ∫ p : ℝ in (0 : ℝ)..1, expandedForm reciprocal true s 1 p

/-- Actual reversegraph plus the unchanged genuine R6 lower arc has the old two periods. -/
theorem note9FullPeriod_eq (reciprocal : Bool) {s : ℂ} (hs : s ∈ lowerContourDomain) (l : ℝ) :
    note9FullPeriod reciprocal s l =
      if reciprocal then nativeLowerContourReciprocalPeriod s else nativeLowerContourPeriod s := by
  rw [note9FullPeriod, note9TopPeriod_constant reciprocal hs l 0,
    note9_initial_top_integral reciprocal hs, ← expanded_terminal_line_integral]
  cases reciprocal
  · exact expandedLowerPeriod_eq hs 1
  · exact expandedLowerReciprocalPeriod_eq hs 1

/-- Explicitly based at -4: the five remaining graph pieces, fixed lower arc, then -6 to -4. -/
def nativeNote9CWPeriod (s : ℂ) : ℂ :=
  (∑ i : Fin 5, ∫ p : ℝ in (0 : ℝ)..1, note9Form false i.succ s 1 p) +
    (∫ p : ℝ in (0 : ℝ)..1, expandedForm false true s 1 p) +
      ∫ p : ℝ in (0 : ℝ)..1, note9Form false 0 s 1 p

def nativeNote9CWReciprocalPeriod (s : ℂ) : ℂ :=
  (∑ i : Fin 5, ∫ p : ℝ in (0 : ℝ)..1, note9Form true i.succ s 1 p) +
    (∫ p : ℝ in (0 : ℝ)..1, expandedForm true true s 1 p) +
      ∫ p : ℝ in (0 : ℝ)..1, note9Form true 0 s 1 p

lemma note9_cyclic_base_J (s : ℂ) : nativeNote9CWPeriod s = note9FullPeriod false s 1 := by
  unfold nativeNote9CWPeriod note9FullPeriod note9TopPeriod
  rw [Fin.sum_univ_succ (fun i : Fin 6 => ∫ p : ℝ in (0 : ℝ)..1, note9Form false i s 1 p)]
  ring

lemma note9_cyclic_base_L (s : ℂ) :
    nativeNote9CWReciprocalPeriod s = note9FullPeriod true s 1 := by
  unfold nativeNote9CWReciprocalPeriod note9FullPeriod note9TopPeriod
  rw [Fin.sum_univ_succ (fun i : Fin 6 => ∫ p : ℝ in (0 : ℝ)..1, note9Form true i s 1 p)]
  ring

theorem nativeNote9CWPeriod_eq {s : ℂ} (hs : s ∈ lowerContourDomain) :
    nativeNote9CWPeriod s = nativeLowerContourPeriod s := by
  rw [note9_cyclic_base_J]
  exact note9FullPeriod_eq false hs 1

theorem nativeNote9CWReciprocalPeriod_eq {s : ℂ} (hs : s ∈ lowerContourDomain) :
    nativeNote9CWReciprocalPeriod s = nativeLowerContourReciprocalPeriod s := by
  rw [note9_cyclic_base_L]
  exact note9FullPeriod_eq true hs 1

end WP.Analysis.PainleveNativeNote9Graph
