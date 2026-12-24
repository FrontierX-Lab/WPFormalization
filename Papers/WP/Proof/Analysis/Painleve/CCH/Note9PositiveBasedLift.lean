import Papers.WP.Proof.Analysis.Painleve.CCH.Note9FullPeriodsPF
import Papers.WP.Proof.Analysis.Painleve.CCH.ActualPeriodFrobeniusNormalForm

/-! Reverse the whole based loop and flip its sheet. This preserves static periods only:
the actual 784/(625*x^4) du forcing is not asserted invariant. -/
noncomputable section
namespace WP.Analysis.PainleveNote9FullDomain
open Complex Set Filter Metric MeasureTheory PainleveNativeElliptic PainleveNativeLowerContour
open PainleveNativeExpandedLower PainleveNativeNote9Graph PainleveNativeContourVariation
open PainleveActualFrobenius
open scoped Topology

def positivePieceIndex : Fin 7 → Fin 7 := ![0, 6, 5, 4, 3, 2, 1]
def positiveNextIndex : Fin 7 → Fin 7 := ![1, 2, 3, 4, 5, 6, 0]
def positivePieceCoordinate (i : Fin 7) (p : ℝ) : ℂ :=
  fullPieceCoordinate (positivePieceIndex i) (1 - p)
def positivePieceRoot (i : Fin 7) (s : ℂ) (p : ℝ) : ℂ :=
  -fullPieceRoot (positivePieceIndex i) s (1 - p)
def positivePieceVelocity (i : Fin 7) (p : ℝ) : ℂ :=
  -fullPieceVelocity (positivePieceIndex i) (1 - p)

lemma positivePieceCoordinate_hasDerivAt (i : Fin 7) (p : ℝ) :
    HasDerivAt (positivePieceCoordinate i) (positivePieceVelocity i p) p := by
  have ht : HasDerivAt (fun q : ℝ => 1 - q) (-1) p := by
    simpa using ((hasDerivAt_id p).const_sub 1)
  have hh := (fullPieceCoordinate_hasDerivAt (positivePieceIndex i) (1 - p)).scomp p ht
  convert hh using 1
  · rfl
  · simp only [positivePieceVelocity, neg_one_smul]

def positiveNote9Period (s : ℂ) : ℂ :=
  ∑ i : Fin 7, ∫ p : ℝ in (0 : ℝ)..1, positivePieceRoot i s p * positivePieceVelocity i p
def positiveNote9ReciprocalPeriod (s : ℂ) : ℂ :=
  ∑ i : Fin 7, ∫ p : ℝ in (0 : ℝ)..1, positivePieceVelocity i p / positivePieceRoot i s p

lemma positivePieceIndex_involutive : Function.Involutive positivePieceIndex := by
  intro i
  fin_cases i <;> norm_num [positivePieceIndex]

def positivePieceEquiv : Fin 7 ≃ Fin 7 where
  toFun := positivePieceIndex
  invFun := positivePieceIndex
  left_inv := positivePieceIndex_involutive
  right_inv := positivePieceIndex_involutive

lemma positive_piece_period (i : Fin 7) (s : ℂ) :
    (∫ p : ℝ in (0 : ℝ)..1, positivePieceRoot i s p * positivePieceVelocity i p) =
      fullPiecePeriod (positivePieceIndex i) s := by
  have he : (fun p => positivePieceRoot i s p * positivePieceVelocity i p) =
      fun p : ℝ => fullPieceRoot (positivePieceIndex i) s (1 - p) *
        fullPieceVelocity (positivePieceIndex i) (1 - p) := by
    funext p
    simp [positivePieceRoot, positivePieceVelocity]
  rw [he]
  simpa only [sub_self, sub_zero, fullPiecePeriod] using
    intervalIntegral.integral_comp_sub_left
      (fun p => fullPieceRoot (positivePieceIndex i) s p *
        fullPieceVelocity (positivePieceIndex i) p)
      (a := (0 : ℝ)) (b := 1) 1

lemma positive_piece_reciprocal (i : Fin 7) (s : ℂ) :
    (∫ p : ℝ in (0 : ℝ)..1, positivePieceVelocity i p / positivePieceRoot i s p) =
      fullPieceReciprocal (positivePieceIndex i) s := by
  have he : (fun p => positivePieceVelocity i p / positivePieceRoot i s p) =
      fun p : ℝ => fullPieceVelocity (positivePieceIndex i) (1 - p) /
        fullPieceRoot (positivePieceIndex i) s (1 - p) := by
    funext p
    simp [positivePieceRoot, positivePieceVelocity]
  rw [he]
  simpa only [sub_self, sub_zero, fullPieceReciprocal] using
    intervalIntegral.integral_comp_sub_left
      (fun p => fullPieceVelocity (positivePieceIndex i) p /
        fullPieceRoot (positivePieceIndex i) s p)
      (a := (0 : ℝ)) (b := 1) 1

/-- Both signs are derived by actual velocity/root substitution, not chosen to match B. -/
theorem positiveNote9Period_eq (s : ℂ) : positiveNote9Period s = nativeNote9CWPeriod s := by
  unfold positiveNote9Period
  simp only [positive_piece_period]
  rw [← fullLiteralPeriod_eq]
  exact positivePieceEquiv.sum_comp (fun i => fullPiecePeriod i s)

theorem positiveNote9ReciprocalPeriod_eq (s : ℂ) :
    positiveNote9ReciprocalPeriod s = nativeNote9CWReciprocalPeriod s := by
  unfold positiveNote9ReciprocalPeriod
  simp only [positive_piece_reciprocal]
  rw [← fullLiteralReciprocal_eq]
  exact positivePieceEquiv.sum_comp (fun i => fullPieceReciprocal i s)

lemma positivePieceCoordinate_join (i : Fin 7) :
    positivePieceCoordinate i 1 = positivePieceCoordinate (positiveNextIndex i) 0 := by
  fin_cases i
  · change note9Point 0 1 (1 - 1) = expandedArc 1 (1 - 0)
    rw [sub_self, sub_zero, (note9Point_endpoints 0 1).1,
      (expanded_coordinates_endpoints 1).2.2.2]
    norm_num [note9Vertex, note9X, note9Y, expandedA, contourWeight_one]
  · change expandedArc 1 (1 - 1) = note9Point 5 1 (1 - 0)
    rw [sub_self, sub_zero, (note9Point_endpoints 5 1).2,
      (expanded_coordinates_endpoints 1).2.2.1]
    norm_num [note9Vertex, note9X, note9Y, expandedB, contourWeight_one]
  · change note9Point 5 1 (1 - 1) = note9Point 4 1 (1 - 0)
    simpa only [sub_self, sub_zero,
      show (4 : Fin 5).succ = (5 : Fin 6) by decide,
      show (4 : Fin 5).castSucc = (4 : Fin 6) by decide] using
      (note9_adjacent_coordinates 4 1).symm
  · change note9Point 4 1 (1 - 1) = note9Point 3 1 (1 - 0)
    simpa only [sub_self, sub_zero,
      show (3 : Fin 5).succ = (4 : Fin 6) by decide,
      show (3 : Fin 5).castSucc = (3 : Fin 6) by decide] using
      (note9_adjacent_coordinates 3 1).symm
  · change note9Point 3 1 (1 - 1) = note9Point 2 1 (1 - 0)
    simpa only [sub_self, sub_zero,
      show (2 : Fin 5).succ = (3 : Fin 6) by decide,
      show (2 : Fin 5).castSucc = (2 : Fin 6) by decide] using
      (note9_adjacent_coordinates 2 1).symm
  · change note9Point 2 1 (1 - 1) = note9Point 1 1 (1 - 0)
    simpa only [sub_self, sub_zero,
      show (1 : Fin 5).succ = (2 : Fin 6) by decide,
      show (1 : Fin 5).castSucc = (1 : Fin 6) by decide] using
      (note9_adjacent_coordinates 1 1).symm
  · change note9Point 1 1 (1 - 1) = note9Point 0 1 (1 - 0)
    simpa only [sub_self, sub_zero,
      show (0 : Fin 5).succ = (1 : Fin 6) by decide,
      show (0 : Fin 5).castSucc = (0 : Fin 6) by decide] using
      (note9_adjacent_coordinates 0 1).symm

lemma positivePieceRoot_join (i : Fin 7) {s : ℂ} (hs : s ∈ note9FullDomain) :
    positivePieceRoot i s 1 = positivePieceRoot (positiveNextIndex i) s 0 := by
  fin_cases i
  · change -note9Root 0 s 1 (1 - 1) = -expandedArcRoot s 1 (1 - 0)
    simpa only [sub_self, sub_zero] using congrArg Neg.neg (full_note9_outer_glue hs).2.symm
  · change -expandedArcRoot s 1 (1 - 1) = -note9Root 5 s 1 (1 - 0)
    simpa only [sub_self, sub_zero] using congrArg Neg.neg (full_note9_outer_glue hs).1.symm
  · change -note9Root 5 s 1 (1 - 1) = -note9Root 4 s 1 (1 - 0)
    simpa only [sub_self, sub_zero,
      show (4 : Fin 5).succ = (5 : Fin 6) by decide,
      show (4 : Fin 5).castSucc = (4 : Fin 6) by decide] using
      congrArg Neg.neg (note9_adjacent_roots 4 s 1).symm
  · change -note9Root 4 s 1 (1 - 1) = -note9Root 3 s 1 (1 - 0)
    simpa only [sub_self, sub_zero,
      show (3 : Fin 5).succ = (4 : Fin 6) by decide,
      show (3 : Fin 5).castSucc = (3 : Fin 6) by decide] using
      congrArg Neg.neg (note9_adjacent_roots 3 s 1).symm
  · change -note9Root 3 s 1 (1 - 1) = -note9Root 2 s 1 (1 - 0)
    simpa only [sub_self, sub_zero,
      show (2 : Fin 5).succ = (3 : Fin 6) by decide,
      show (2 : Fin 5).castSucc = (2 : Fin 6) by decide] using
      congrArg Neg.neg (note9_adjacent_roots 2 s 1).symm
  · change -note9Root 2 s 1 (1 - 1) = -note9Root 1 s 1 (1 - 0)
    simpa only [sub_self, sub_zero,
      show (1 : Fin 5).succ = (2 : Fin 6) by decide,
      show (1 : Fin 5).castSucc = (1 : Fin 6) by decide] using
      congrArg Neg.neg (note9_adjacent_roots 1 s 1).symm
  · change -note9Root 1 s 1 (1 - 1) = -note9Root 0 s 1 (1 - 0)
    simpa only [sub_self, sub_zero,
      show (0 : Fin 5).succ = (1 : Fin 6) by decide,
      show (0 : Fin 5).castSucc = (0 : Fin 6) by decide] using
      congrArg Neg.neg (note9_adjacent_roots 0 s 1).symm

lemma positivePieceRoot_square (i : Fin 7) (s : ℂ) (p : ℝ) :
    positivePieceRoot i s p ^ 2 = nativeCubic (positivePieceCoordinate i p) s := by
  simpa only [positivePieceRoot, positivePieceCoordinate, neg_sq] using
    fullPieceRoot_square (positivePieceIndex i) s (1 - p)

lemma positivePieceRoot_ne_zero (i : Fin 7) {s : ℂ} (hs : s ∈ note9FullDomain)
    {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) : positivePieceRoot i s p ≠ 0 :=
  neg_ne_zero.mpr (fullPieceRoot_ne_zero (positivePieceIndex i) hs ⟨by linarith [hp.2],
    by linarith [hp.1]⟩)

def positivePiecePoint (i : Fin 7) (s : ℂ) (hs : s ∈ note9FullDomain)
    (p : unitInterval) : lowerContourFiber s :=
  ⟨(positivePieceCoordinate i p, ((Real.sqrt 3 : ℝ) : ℂ) * positivePieceRoot i s p),
    lowerContour_regular_point _ _ _ (positivePieceRoot_square i s p)
      (positivePieceRoot_ne_zero i hs p.property)⟩

lemma positivePiecePoint_continuous (i : Fin 7) (s : ℂ) (hs : s ∈ note9FullDomain) :
    Continuous (positivePiecePoint i s hs) := by
  have hU : Continuous (fun p : unitInterval => positivePieceCoordinate i p) :=
    (fullPieceCoordinate_continuous (positivePieceIndex i)).comp
      (continuous_const.sub continuous_subtype_val)
  have hR : ContinuousOn (positivePieceRoot i s) (Icc (0 : ℝ) 1) := by
    intro p hp
    have hr := fullPieceRoot_time_hasDerivAt (positivePieceIndex i) hs
      (show 1 - p ∈ Icc (0 : ℝ) 1 from ⟨by linarith [hp.2], by linarith [hp.1]⟩)
    have ht : HasDerivAt (fun q : ℝ => 1 - q) (-1) p := by
      simpa using ((hasDerivAt_id p).const_sub 1)
    have hh := (hr.scomp p ht).neg
    exact hh.continuousAt.continuousWithinAt
  exact (hU.prodMk (continuous_const.mul hR.domRestrict)).subtype_mk _

lemma positivePiecePoint_join (i : Fin 7) (s : ℂ) (hs : s ∈ note9FullDomain) :
    positivePiecePoint i s hs 1 = positivePiecePoint (positiveNextIndex i) s hs 0 := by
  apply Subtype.ext
  apply Prod.ext
  · exact positivePieceCoordinate_join i
  · exact congrArg (fun r => ((Real.sqrt 3 : ℝ) : ℂ) * r) (positivePieceRoot_join i hs)

def positivePiecePath (i : Fin 7) (s : ℂ) (hs : s ∈ note9FullDomain) :
    Path (positivePiecePoint i s hs 0) (positivePiecePoint (positiveNextIndex i) s hs 0) where
  toFun := positivePiecePoint i s hs
  continuous_toFun := positivePiecePoint_continuous i s hs
  source' := rfl
  target' := positivePiecePoint_join i s hs

/-- One actual glued Weierstrass-regular based path, with all seven original pieces. -/
def positiveNote9BasedCycle (s : ℂ) (hs : s ∈ note9FullDomain) :
    Path (positivePiecePoint 0 s hs 0) (positivePiecePoint 0 s hs 0) :=
  (positivePiecePath 0 s hs).trans ((positivePiecePath 1 s hs).trans
    ((positivePiecePath 2 s hs).trans ((positivePiecePath 3 s hs).trans
      ((positivePiecePath 4 s hs).trans ((positivePiecePath 5 s hs).trans
        (positivePiecePath 6 s hs))))))

lemma positive_base_coordinate : positivePieceCoordinate 0 0 = -4 := by
  change note9Point 0 1 (1 - 0) = _
  rw [sub_zero, (note9Point_endpoints 0 1).2]
  norm_num [note9Vertex, note9X, note9Y]

lemma positive_base_root (s : ℂ) : positivePieceRoot 0 s 0 = sqrt (s - 16 / 3) := by
  change -(-sqrt (nativeCubic (note9Point 0 1 (1 - 0)) s)) = _
  rw [neg_neg, show note9Point 0 1 (1 - 0) = (-4 : ℂ) from positive_base_coordinate]
  congr 1
  unfold nativeCubic
  ring

lemma positive_base_zero_value : sqrt (-16 / 3 : ℂ) = 4 * I / (Real.sqrt 3 : ℂ) := by
  have hs : ((4 : ℂ) * I / (Real.sqrt 3 : ℂ)) ^ 2 = (-16 / 3 : ℂ) := by
    rw [div_pow, mul_pow, Complex.I_sq, native_vertical_scale_sq]
    norm_num
  have he : (4 : ℂ) * I / (Real.sqrt 3 : ℂ) = ((4 / Real.sqrt 3 : ℝ) : ℂ) * I := by
    push_cast
    ring
  have hre : 0 ≤ ((4 : ℂ) * I / (Real.sqrt 3 : ℂ)).re := by rw [he]; simp
  have him : 0 ≤ ((4 : ℂ) * I / (Real.sqrt 3 : ℂ)).im := by
    rw [he]
    simpa only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im, mul_one, mul_zero, add_zero] using
      div_nonneg (by norm_num : (0 : ℝ) ≤ 4) (Real.sqrt_nonneg 3)
  rw [← hs]
  exact lowerSqrt_square_upper_quadrant hre him

/-- The correct positive base-sheet limit; no actual h' or return estimate is assumed. -/
theorem positive_base_root_zero_limit :
    Tendsto (fun s => positivePieceRoot 0 s 0) (𝓝[note9FullDomain] (0 : ℂ))
      (𝓝 (4 * I / (Real.sqrt 3 : ℂ))) := by
  have hE : Tendsto (fun s : ℂ => s - 16 / 3) (𝓝[note9FullDomain] (0 : ℂ))
      (𝓝 (-16 / 3 : ℂ)) := by
    have hc : Continuous (fun s : ℂ => s - 16 / 3) := continuous_id.sub continuous_const
    convert (hc.tendsto 0).mono_left nhdsWithin_le_nhds using 1
    norm_num
  have hmem : ∀ᶠ s : ℂ in 𝓝[note9FullDomain] (0 : ℂ), s ∈ note9FullDomain :=
    self_mem_nhdsWithin
  have hh := lowerSqrt_tendsto_of_upper hE
    (hmem.mono fun s hs => by simpa using hs.1.le) (by norm_num)
  simpa only [positive_base_root, positive_base_zero_value] using hh

/-- The physically positive lift transports the same local actual Frobenius normalization. -/
theorem positiveNote9Period_local_normal_form {s : ℂ} (hs : s ∈ actualFrobeniusDomain) :
    positiveNote9Period s = 2 * actualFrobeniusA * actualFrobeniusF0 s +
      2 * actualFrobeniusB * actualFrobeniusF1 s := by
  rw [positiveNote9Period_eq, nativeNote9CWPeriod_eq (actualFrobenius_upper hs)]
  exact actualPeriod_frobenius_normal_form hs

end WP.Analysis.PainleveNote9FullDomain
