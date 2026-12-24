import Papers.WP.Proof.Analysis.Painleve.CCH.NativeLowerContourGlue

/-! A genuinely glued regular-locus loop and its actual two-piece periods.
The contour remains a candidate: no paper-C homotopy or root basis is assumed. -/
noncomputable section
namespace WP.Analysis.PainleveNativeLowerContour
open Complex Set Filter MeasureTheory PainleveNativeElliptic
open scoped Topology

lemma lowerArc_center_radius (t : ℝ) :
    ‖lowerArcCoordinate (t : ℂ) + 3 / 2‖ = (5 / 2 : ℝ) := by
  have he : lowerArcCoordinate (t : ℂ) + 3 / 2 =
      (5 / 2 : ℂ) * lowerArcPhase (t : ℂ) := by unfold lowerArcCoordinate; ring
  rw [he, norm_mul, lowerArcPhase_real_norm]
  norm_num

lemma lowerArc_im_nonpos {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (lowerArcCoordinate (t : ℂ)).im ≤ 0 := by
  have hs : 0 ≤ Real.sin (Real.pi * t) := Real.sin_nonneg_of_mem_Icc
    ⟨mul_nonneg Real.pi_pos.le ht.1,
      by nlinarith [mul_nonneg Real.pi_pos.le (sub_nonneg.mpr ht.2)]⟩
  norm_num [lowerArcCoordinate, lowerArcPhase, Complex.exp_im,
    Complex.mul_im, Complex.mul_re] at ⊢
  nlinarith

def lowerContourFiber (s : ℂ) :=
  {p : ℂ × ℂ | (nativeWeierstrass s).toAffine.Nonsingular p.1 p.2}

def lowerLinePoint (s : ℂ) (hs : s ∈ lowerContourDomain) (t : ℝ) : lowerContourFiber s :=
  ⟨(lowerLineCoordinate (t : ℂ), ((Real.sqrt 3 : ℝ) : ℂ) * lowerLineRoot s (t : ℂ)),
    lowerContour_regular_point _ _ _ (lowerLineRoot_square s t) (lowerLineRoot_ne_zero hs t)⟩

def lowerArcPoint (s : ℂ) (hs : s ∈ lowerContourDomain) (t : ℝ) : lowerContourFiber s :=
  ⟨(lowerArcCoordinate (t : ℂ), ((Real.sqrt 3 : ℝ) : ℂ) * lowerArcRoot s (t : ℂ)),
    lowerContour_regular_point _ _ _ (lowerArcRoot_square s t) (lowerArcRoot_ne_zero hs t)⟩

lemma lowerLineCoordinate_real_continuous :
    Continuous (fun t : ℝ => lowerLineCoordinate (t : ℂ)) :=
  continuous_iff_continuousAt.mpr fun t =>
    (lowerLine_hasDerivAt (t : ℂ)).comp_ofReal.continuousAt

lemma lowerArcCoordinate_real_continuous :
    Continuous (fun t : ℝ => lowerArcCoordinate (t : ℂ)) :=
  continuous_iff_continuousAt.mpr fun t =>
    (lowerArc_hasDerivAt (t : ℂ)).comp_ofReal.continuousAt

lemma lowerArcVelocity_real_continuous : Continuous (fun t : ℝ => lowerArcVelocity (t : ℂ)) := by
  unfold lowerArcVelocity lowerArcPhase
  fun_prop

lemma lowerLinePoint_continuous (s : ℂ) (hs : s ∈ lowerContourDomain) :
    Continuous (lowerLinePoint s hs) :=
  (lowerLineCoordinate_real_continuous.prodMk
    (continuous_const.mul (lowerLineRoot_real_continuous hs))).subtype_mk _

lemma lowerArcPoint_continuous (s : ℂ) (hs : s ∈ lowerContourDomain) :
    Continuous (lowerArcPoint s hs) :=
  (lowerArcCoordinate_real_continuous.prodMk
    (continuous_const.mul (lowerArcRoot_real_continuous hs))).subtype_mk _

lemma lowerContourPoint_join {s : ℂ} (hs : s ∈ lowerContourDomain) :
    lowerLinePoint s hs 1 = lowerArcPoint s hs 0 := by
  apply Subtype.ext
  apply Prod.ext
  · change lowerLineCoordinate (1 : ℂ) = lowerArcCoordinate 0
    rw [lowerLine_endpoints.2, lowerArc_endpoints.1]
  · change ((Real.sqrt 3 : ℝ) : ℂ) * lowerLineRoot s 1 =
      ((Real.sqrt 3 : ℝ) : ℂ) * lowerArcRoot s 0
    rw [lowerContour_join hs]

lemma lowerContourPoint_closed {s : ℂ} (hs : s ∈ lowerContourDomain) :
    lowerArcPoint s hs 1 = lowerLinePoint s hs 0 := by
  apply Subtype.ext
  apply Prod.ext
  · change lowerArcCoordinate (1 : ℂ) = lowerLineCoordinate 0
    rw [lowerArc_endpoints.2, lowerLine_endpoints.1]
  · change ((Real.sqrt 3 : ℝ) : ℂ) * lowerArcRoot s 1 =
      ((Real.sqrt 3 : ℝ) : ℂ) * lowerLineRoot s 0
    rw [lowerContour_closed hs]

def nativeLowerLinePath (s : ℂ) (hs : s ∈ lowerContourDomain) :
    Path (lowerLinePoint s hs 0) (lowerLinePoint s hs 1) :=
  Path.ofLine (lowerLinePoint_continuous s hs).continuousOn rfl rfl

def nativeLowerArcPath (s : ℂ) (hs : s ∈ lowerContourDomain) :
    Path (lowerLinePoint s hs 1) (lowerLinePoint s hs 0) :=
  Path.ofLine (lowerArcPoint_continuous s hs).continuousOn
    (lowerContourPoint_join hs).symm (lowerContourPoint_closed hs)

/-- Actual regular-locus closed path, with both endpoint identifications proved. -/
def nativeLowerContourCycle (s : ℂ) (hs : s ∈ lowerContourDomain) :
    Path (lowerLinePoint s hs 0) (lowerLinePoint s hs 0) :=
  (nativeLowerLinePath s hs).trans (nativeLowerArcPath s hs)

lemma nativeLowerContourCycle_midpoint (s : ℂ) (hs : s ∈ lowerContourDomain) :
    nativeLowerContourCycle s hs ⟨1 / 2, by norm_num⟩ = lowerLinePoint s hs 1 := by
  rw [nativeLowerContourCycle, Path.trans_apply]
  norm_num [nativeLowerLinePath, Path.ofLine]

lemma nativeLowerContourCycle_nonconstant (s : ℂ) (hs : s ∈ lowerContourDomain) :
    nativeLowerContourCycle s hs ⟨1 / 2, by norm_num⟩ ≠
      nativeLowerContourCycle s hs 0 := by
  rw [nativeLowerContourCycle_midpoint, Path.source]
  intro he
  have hh := congrArg (fun p : lowerContourFiber s => (p : ℂ × ℂ).1) he
  change lowerLineCoordinate (1 : ℂ) = lowerLineCoordinate 0 at hh
  rw [lowerLine_endpoints.2, lowerLine_endpoints.1] at hh
  norm_num at hh

/-- Actual r du over the real segment followed by the clockwise lower arc. -/
def nativeLowerContourPeriod (s : ℂ) : ℂ :=
  (∫ t : ℝ in (0 : ℝ)..1, lowerLineRoot s (t : ℂ) * lowerLineVelocity (t : ℂ)) +
    ∫ t : ℝ in (0 : ℝ)..1, lowerArcRoot s (t : ℂ) * lowerArcVelocity (t : ℂ)

/-- Actual du/r on precisely the same two-piece lift and orientation. -/
def nativeLowerContourReciprocalPeriod (s : ℂ) : ℂ :=
  (∫ t : ℝ in (0 : ℝ)..1, lowerLineVelocity (t : ℂ) / lowerLineRoot s (t : ℂ)) +
    ∫ t : ℝ in (0 : ℝ)..1, lowerArcVelocity (t : ℂ) / lowerArcRoot s (t : ℂ)

lemma nativeLowerContourPeriod_integrable {s : ℂ} (hs : s ∈ lowerContourDomain) :
    IntervalIntegrable (fun t : ℝ => lowerLineRoot s (t : ℂ) *
      lowerLineVelocity (t : ℂ)) volume 0 1 ∧
    IntervalIntegrable (fun t : ℝ => lowerArcRoot s (t : ℂ) *
      lowerArcVelocity (t : ℂ)) volume 0 1 :=
  ⟨((lowerLineRoot_real_continuous hs).mul continuous_const).intervalIntegrable 0 1,
    ((lowerArcRoot_real_continuous hs).mul lowerArcVelocity_real_continuous).intervalIntegrable 0 1⟩

lemma nativeLowerContourReciprocalPeriod_integrable {s : ℂ} (hs : s ∈ lowerContourDomain) :
    IntervalIntegrable (fun t : ℝ => lowerLineVelocity (t : ℂ) /
      lowerLineRoot s (t : ℂ)) volume 0 1 ∧
    IntervalIntegrable (fun t : ℝ => lowerArcVelocity (t : ℂ) /
      lowerArcRoot s (t : ℂ)) volume 0 1 :=
  ⟨(continuous_const.div (lowerLineRoot_real_continuous hs)
      (lowerLineRoot_ne_zero hs)).intervalIntegrable 0 1,
    (lowerArcVelocity_real_continuous.div (lowerArcRoot_real_continuous hs)
      (lowerArcRoot_ne_zero hs)).intervalIntegrable 0 1⟩

lemma nativeLowerContourPeriod_eq_pullback (s : ℂ) :
    nativeLowerContourPeriod s =
      (∫ t : ℝ in (0 : ℝ)..1, lowerLineRoot s (t : ℂ) *
        deriv (fun x : ℝ => lowerLineCoordinate (x : ℂ)) t) +
      ∫ t : ℝ in (0 : ℝ)..1, lowerArcRoot s (t : ℂ) *
        deriv (fun x : ℝ => lowerArcCoordinate (x : ℂ)) t := by
  unfold nativeLowerContourPeriod
  congr 1
  · apply intervalIntegral.integral_congr
    intro t _
    dsimp only
    rw [(lowerLine_hasDerivAt (t : ℂ)).comp_ofReal.deriv]
  · apply intervalIntegral.integral_congr
    intro t _
    dsimp only
    rw [(lowerArc_hasDerivAt (t : ℂ)).comp_ofReal.deriv]

end WP.Analysis.PainleveNativeLowerContour
