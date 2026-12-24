import Papers.WP.Proof.Analysis.Painleve.GIKM.CrossRayCauchyOperator
import Papers.WP.Proof.Analysis.Painleve.GIKM.RealLineCauchyFourier
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator

/-! The same-arc boundary operators obtained by zero extension to the line. -/

noncomputable section
set_option autoImplicit false

namespace WP.Analysis.PainleveCauchyActual

open Filter MeasureTheory Set
open scoped ENNReal

private abbrev WholeLineL2 : Type := Lp ℂ 2 (volume : Measure ℝ)

/-- The original length measure restricted to a real contour parameter set. -/
abbrev RestrictedLineL2 (s : Set ℝ) : Type := Lp ℂ 2 (volume.restrict s)

private lemma extendRestrictedLine_memLp {s : Set ℝ} (hs : MeasurableSet s)
    (f : RestrictedLineL2 s) :
    MemLp (s.indicator f) 2 (volume : Measure ℝ) :=
  (memLp_indicator_iff_restrict hs).mpr (Lp.memLp f)

def extendRestrictedLine {s : Set ℝ} (hs : MeasurableSet s) (f : RestrictedLineL2 s) :
    WholeLineL2 :=
  (extendRestrictedLine_memLp hs f).toLp (s.indicator f)

lemma extendRestrictedLine_ae {s : Set ℝ} (hs : MeasurableSet s)
    (f : RestrictedLineL2 s) :
    (extendRestrictedLine hs f : ℝ → ℂ) =ᵐ[(volume : Measure ℝ)] s.indicator f :=
  (extendRestrictedLine_memLp hs f).coeFn_toLp

private lemma norm_extendRestrictedLine {s : Set ℝ} (hs : MeasurableSet s)
    (f : RestrictedLineL2 s) :
    ‖extendRestrictedLine hs f‖ = ‖f‖ := by
  rw [extendRestrictedLine, Lp.norm_toLp, eLpNorm_indicator_eq_eLpNorm_restrict hs, Lp.norm_def]

private lemma extendRestrictedLine_sub {s : Set ℝ} (hs : MeasurableSet s)
    (f g : RestrictedLineL2 s) :
    extendRestrictedLine hs (f - g) = extendRestrictedLine hs f - extendRestrictedLine hs g := by
  apply Lp.ext
  have hfg : ∀ᵐ x ∂(volume : Measure ℝ), x ∈ s → (f - g) x = f x - g x :=
    (ae_restrict_iff' hs).mp (Lp.coeFn_sub f g)
  filter_upwards [extendRestrictedLine_ae hs (f - g), extendRestrictedLine_ae hs f,
    extendRestrictedLine_ae hs g,
    Lp.coeFn_sub (extendRestrictedLine hs f) (extendRestrictedLine hs g),
    hfg] with x h₁ h₂ h₃ hd h₄
  rw [h₁, hd, Pi.sub_apply, h₂, h₃]
  by_cases hx : x ∈ s
  · simp only [indicator_of_mem hx, h₄ hx]
  · simp only [indicator_of_notMem hx, sub_zero]

private lemma restrictLine_memLp (s : Set ℝ) (f : WholeLineL2) : MemLp f 2 (volume.restrict s) :=
  (Lp.memLp f).mono_measure Measure.restrict_le_self

def restrictLine (s : Set ℝ) (f : WholeLineL2) : RestrictedLineL2 s :=
  (restrictLine_memLp s f).toLp f

lemma restrictLine_ae (s : Set ℝ) (f : WholeLineL2) :
    (restrictLine s f : ℝ → ℂ) =ᵐ[volume.restrict s] f :=
  (restrictLine_memLp s f).coeFn_toLp

lemma norm_restrictLine_le (s : Set ℝ) (f : WholeLineL2) : ‖restrictLine s f‖ ≤ ‖f‖ := by
  rw [restrictLine, Lp.norm_toLp, Lp.norm_def]
  exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top f) (eLpNorm_mono_measure _ Measure.restrict_le_self)

lemma restrictLine_sub (s : Set ℝ) (f g : WholeLineL2) :
    restrictLine s (f - g) = restrictLine s f - restrictLine s g := by
  apply Lp.ext
  have hfg : (f - g : WholeLineL2) =ᵐ[volume.restrict s] (fun x => f x - g x) :=
    ae_mono Measure.restrict_le_self (Lp.coeFn_sub f g)
  filter_upwards [restrictLine_ae s (f - g), restrictLine_ae s f, restrictLine_ae s g,
    Lp.coeFn_sub (restrictLine s f) (restrictLine s g), hfg] with x h₁ h₂ h₃ hd h₄
  rw [h₁, hd, Pi.sub_apply, h₂, h₃, h₄]

/-- Restriction of a full-line L² function is a contraction. -/
theorem lipschitz_restrictLine (s : Set ℝ) : LipschitzWith 1 (restrictLine s) := by
  apply LipschitzWith.of_dist_le_mul
  intro f g
  rw [dist_eq_norm, dist_eq_norm, ← restrictLine_sub, NNReal.coe_one, one_mul]
  exact norm_restrictLine_le s (f - g)

lemma restrictLine_extend {s : Set ℝ} (hs : MeasurableSet s) (f : RestrictedLineL2 s) :
    restrictLine s (extendRestrictedLine hs f) = f := by
  apply Lp.ext
  filter_upwards [restrictLine_ae s (extendRestrictedLine hs f),
    ae_mono Measure.restrict_le_self (extendRestrictedLine_ae hs f),
    ae_restrict_mem (μ := (volume : Measure ℝ)) hs] with x h₁ h₂ hx
  rw [h₁, h₂, indicator_of_mem hx]

/-- The upper same-arc boundary trace in the original real parameter. -/
def upperRestrictedLineCauchyProjection {s : Set ℝ} (hs : MeasurableSet s)
    (f : RestrictedLineL2 s) :
    RestrictedLineL2 s :=
  restrictLine s (upperCauchyProjection (extendRestrictedLine hs f))

/-- The lower same-arc boundary trace in the original real parameter. -/
def lowerRestrictedLineCauchyProjection {s : Set ℝ} (hs : MeasurableSet s)
    (f : RestrictedLineL2 s) :
    RestrictedLineL2 s :=
  restrictLine s (lowerCauchyProjection (extendRestrictedLine hs f))

theorem norm_upperRestrictedLineCauchyProjection_le {s : Set ℝ} (hs : MeasurableSet s)
    (f : RestrictedLineL2 s) : ‖upperRestrictedLineCauchyProjection hs f‖ ≤ ‖f‖ :=
  (norm_restrictLine_le _ _).trans
    ((norm_upperCauchyProjection_le _).trans_eq (norm_extendRestrictedLine hs f))

theorem norm_lowerRestrictedLineCauchyProjection_le {s : Set ℝ} (hs : MeasurableSet s)
    (f : RestrictedLineL2 s) : ‖lowerRestrictedLineCauchyProjection hs f‖ ≤ ‖f‖ :=
  (norm_restrictLine_le _ _).trans
    ((norm_lowerCauchyProjection_le _).trans_eq (norm_extendRestrictedLine hs f))

theorem upper_sub_lowerRestrictedLineCauchyProjection {s : Set ℝ} (hs : MeasurableSet s)
    (f : RestrictedLineL2 s) :
    upperRestrictedLineCauchyProjection hs f - lowerRestrictedLineCauchyProjection hs f = f := by
  rw [upperRestrictedLineCauchyProjection, lowerRestrictedLineCauchyProjection, ← restrictLine_sub,
    upper_sub_lowerCauchyProjection, restrictLine_extend]

theorem lowerRestrictedLineCauchyProjection_sub {s : Set ℝ} (hs : MeasurableSet s)
    (f g : RestrictedLineL2 s) :
    lowerRestrictedLineCauchyProjection hs (f - g) =
      lowerRestrictedLineCauchyProjection hs f - lowerRestrictedLineCauchyProjection hs g := by
  simp only [lowerRestrictedLineCauchyProjection, extendRestrictedLine_sub,
    lowerCauchyProjection_sub, restrictLine_sub]

/-- The upper straight boundary trace on the original positive ray. -/
def upperHalfRayCauchyProjection (f : CauchyHalfRayL2) : CauchyHalfRayL2 :=
  upperRestrictedLineCauchyProjection measurableSet_Ioi f

/-- The lower straight boundary trace on the original positive ray. -/
def lowerHalfRayCauchyProjection (f : CauchyHalfRayL2) : CauchyHalfRayL2 :=
  lowerRestrictedLineCauchyProjection measurableSet_Ioi f

theorem norm_upperHalfRayCauchyProjection_le (f : CauchyHalfRayL2) :
    ‖upperHalfRayCauchyProjection f‖ ≤ ‖f‖ :=
  norm_upperRestrictedLineCauchyProjection_le measurableSet_Ioi f

theorem norm_lowerHalfRayCauchyProjection_le (f : CauchyHalfRayL2) :
    ‖lowerHalfRayCauchyProjection f‖ ≤ ‖f‖ :=
  norm_lowerRestrictedLineCauchyProjection_le measurableSet_Ioi f

theorem upper_sub_lowerHalfRayCauchyProjection (f : CauchyHalfRayL2) :
    upperHalfRayCauchyProjection f - lowerHalfRayCauchyProjection f = f :=
  upper_sub_lowerRestrictedLineCauchyProjection measurableSet_Ioi f

theorem lowerHalfRayCauchyProjection_sub (f g : CauchyHalfRayL2) :
    lowerHalfRayCauchyProjection (f - g) =
      lowerHalfRayCauchyProjection f - lowerHalfRayCauchyProjection g :=
  lowerRestrictedLineCauchyProjection_sub measurableSet_Ioi f g

end WP.Analysis.PainleveCauchyActual
