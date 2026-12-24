import Papers.WP.Proof.Geometry.ActualCuspClassAreaBoundary
import Papers.WP.Proof.Spectral.ActualQuotientPDE

noncomputable section
set_option autoImplicit false
namespace WP.V5.Stage1.CuspObservation
open Set MeasureTheory
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps
open WP.Geometry.HyperbolicMargulis
open WP.V5.Task2.CriticalMoving
open scoped UpperHalfPlane MatrixGroups ENNReal
variable (Γ : Subgroup SL(2,ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

/-- A genuine compact closed band of ONE actual primitive parabolic cusp
class, in the complete quotient with its own actual hyperbolic area. -/
def actualClosedCuspAnnulus (c : ParabolicCuspClass Γ) (e E : ℝ) : Set (ActualPDE.Surface Γ) :=
  closure (cuspClassRegionAt Γ E c) \ cuspClassRegionAt Γ e c

theorem actualClosedCuspAnnulus_closed (c : ParabolicCuspClass Γ) (e E : ℝ) :
    IsClosed (actualClosedCuspAnnulus Γ c e E) :=
  isClosed_closure.sdiff (isOpen_cuspClassRegionAt Γ e c)

theorem actualClosedCuspAnnulus_compact (c : ParabolicCuspClass Γ) (e E : ℝ)
    (he : 0 < e) (heE : e < E) (hE : E < 1/4) :
    IsCompact (actualClosedCuspAnnulus Γ c e E) := by
  unfold actualClosedCuspAnnulus
  rw [cuspClassRegionAt_representative,cuspClassRegionAt_representative,
    closed_annulus_eq_actualCuspBand Γ (cuspClassPrimitive Γ c).val
      (cuspClassPrimitive Γ c).property (cuspClassFrame Γ c) (cuspClassShift Γ c)
      (cuspClassFrame_form Γ c) (cuspClassShift_ne_zero Γ c) e E he heE hE]
  exact isCompact_actualCuspBand Γ _ _ _ _ (cuspClassShift_ne_zero Γ c) _ _

theorem cuspClassRegionAt_mono_actual (c : ParabolicCuspClass Γ) (e E : ℝ) (heE : e ≤ E) :
    cuspClassRegionAt Γ e c ⊆ cuspClassRegionAt Γ E c := by
  rw [cuspClassRegionAt_representative,cuspClassRegionAt_representative]
  rintro p ⟨z,hz,rfl⟩
  refine ⟨z,?_,rfl⟩
  change dist z ((cuspClassPrimitive Γ c).val • z) < 2*E
  change dist z ((cuspClassPrimitive Γ c).val • z) < 2*e at hz
  linarith

theorem actualClosedCuspAnnulus_area (c : ParabolicCuspClass Γ) (e E : ℝ)
    (he : 0 < e) (heE : e < E) (hE : E < 1/4) :
    ActualPDE.surfaceArea Γ (actualClosedCuspAnnulus Γ c e E) =
      ENNReal.ofReal (2*(Real.sinh E-Real.sinh e)) := by
  have heq : e ≤ 1/4 := (heE.trans hE).le
  have hfin : ActualPDE.surfaceArea Γ (cuspClassRegionAt Γ e c) ≠ ⊤ := by
    rw [area_cuspClassRegionAt Γ e he heq]
    exact ENNReal.ofReal_ne_top
  unfold actualClosedCuspAnnulus
  rw [measure_sdiff ((cuspClassRegionAt_mono_actual Γ c e E heE.le).trans subset_closure)
    (isOpen_cuspClassRegionAt Γ e c).measurableSet.nullMeasurableSet hfin]
  rw [area_closure_cuspClassRegionAt Γ E (he.trans heE) hE,
    area_cuspClassRegionAt Γ e he heq,←ENNReal.ofReal_sub (2*Real.sinh E) (q := 2*Real.sinh e) (by positivity)]
  congr 1
  ring

theorem actualClosedCuspAnnulus_area_pos (c : ParabolicCuspClass Γ) (e E : ℝ)
    (he : 0 < e) (heE : e < E) (hE : E < 1/4) :
    0 < ActualPDE.surfaceArea Γ (actualClosedCuspAnnulus Γ c e E) := by
  rw [actualClosedCuspAnnulus_area Γ c e E he heE hE]
  apply ENNReal.ofReal_pos.mpr
  exact mul_pos (by norm_num) (sub_pos.mpr (Real.sinh_lt_sinh.mpr heE))

theorem actualClosedCuspAnnulus_area_finite (c : ParabolicCuspClass Γ) (e E : ℝ)
    (he : 0 < e) (heE : e < E) (hE : E < 1/4) :
    ActualPDE.surfaceArea Γ (actualClosedCuspAnnulus Γ c e E) ≠ ⊤ := by
  rw [actualClosedCuspAnnulus_area Γ c e E he heE hE]
  exact ENNReal.ofReal_ne_top

end WP.V5.Stage1.CuspObservation
