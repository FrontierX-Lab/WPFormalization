import Papers.WP.Proof.Geometry.ActualPhysicalHalfCollarArea.ActualPhysicalHalfCollarArea

/-! Exact paper trimming parameters. The true radius arcosh(b/ell), removed
half-area and full resistance use the original physical length and period-one
collar. No retained mass or random cut identification is assumed. -/

noncomputable section

open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal

namespace WP.V5.Stage1.FermiCollar

open WP.Geometry.HyperbolicModel Axial Axial.Classification Axial.CyclicCoordinates

def physicalTrimmingRadius (ell b : ℝ) : ℝ := Real.arcosh (b / ell)

theorem physicalTrimmingRadius_pos (ell b : ℝ) (hell : 0 < ell) (hb : ell < b) :
    0 < physicalTrimmingRadius ell b := by
  apply Real.arcosh_pos
  exact (lt_div_iff₀ hell).mpr (by simpa only [one_mul] using hb)

theorem physical_trimming_circumference (ell b : ℝ) (hell : 0 < ell) (hb : ell ≤ b) :
    ell * Real.cosh (physicalTrimmingRadius ell b) = b := by
  have hx : 1 ≤ b / ell := (le_div_iff₀ hell).mpr (by simpa only [one_mul] using hb)
  unfold physicalTrimmingRadius
  rw [Real.cosh_arcosh hx]
  field_simp

theorem physical_trimmed_half_area_eq (ell b : ℝ) (hell : 0 < ell) (hb : ell ≤ b) :
    ell * Real.sinh (physicalTrimmingRadius ell b) = Real.sqrt (b ^ 2 - ell ^ 2) := by
  have hr : 0 ≤ physicalTrimmingRadius ell b :=
    Real.arcosh_nonneg ((le_div_iff₀ hell).mpr (by simpa only [one_mul] using hb))
  have hp : 0 ≤ ell * Real.sinh (physicalTrimmingRadius ell b) :=
    mul_nonneg hell.le (Real.sinh_nonneg_iff.mpr hr)
  have hs : Real.sinh (physicalTrimmingRadius ell b) ^ 2 =
      Real.cosh (physicalTrimmingRadius ell b) ^ 2 - 1 := by
    nlinarith [Real.cosh_sq_sub_sinh_sq (physicalTrimmingRadius ell b)]
  calc
    ell * Real.sinh (physicalTrimmingRadius ell b) =
        Real.sqrt ((ell * Real.sinh (physicalTrimmingRadius ell b)) ^ 2) :=
      (Real.sqrt_sq hp).symm
    _ = Real.sqrt (b ^ 2 - ell ^ 2) := by
      congr 1
      calc
        (ell * Real.sinh (physicalTrimmingRadius ell b)) ^ 2 =
            (ell * Real.cosh (physicalTrimmingRadius ell b)) ^ 2 - ell ^ 2 := by
          rw [mul_pow, hs]
          ring
        _ = _ := by rw [physical_trimming_circumference ell b hell hb]

theorem physical_trimmed_half_area_le (ell b : ℝ) (hell : 0 < ell) (hb : ell ≤ b) :
    ell * Real.sinh (physicalTrimmingRadius ell b) ≤ b := by
  rw [physical_trimmed_half_area_eq ell b hell hb]
  calc
    Real.sqrt (b ^ 2 - ell ^ 2) ≤ Real.sqrt (b ^ 2) :=
      Real.sqrt_le_sqrt (sub_le_self _ (sq_nonneg ell))
    _ = b := Real.sqrt_sq (hell.le.trans hb)

theorem actual_cyclic_trimmed_half_collar_area (A : SL(2, ℝ))
    (hA : 2 < |Matrix.trace A.val|) (b : ℝ) (hb : translationLength A < b) :
    letI _cyclicDiscrete : DiscreteTopology (Subgroup.zpowers A) := cyclic_discreteTopology A hA
    letI _cyclicFree : IsCancelSMul (Subgroup.zpowers A) ℍ := cyclic_isCancelSMul A hA
    OrbitSurface.area (Subgroup.zpowers A)
      (OrbitSurface.projection (Subgroup.zpowers A) '' axialClosedHalfCollarCell A hA
        (physicalTrimmingRadius (translationLength A) b)) =
      ENNReal.ofReal (Real.sqrt (b ^ 2 - translationLength A ^ 2)) := by
  let _cyclicDiscrete : DiscreteTopology (Subgroup.zpowers A) := cyclic_discreteTopology A hA
  let _cyclicFree : IsCancelSMul (Subgroup.zpowers A) ℍ := cyclic_isCancelSMul A hA
  rw [actual_cyclic_closed_half_collar_area A hA _
    (physicalTrimmingRadius_pos _ b (translationLength_pos A hA) hb).le,
    physical_trimmed_half_area_eq _ b (translationLength_pos A hA) hb.le]

theorem fullResistance_at_physical_trimming (ell b : ℝ) (hell : 0 < ell) (hb : ell ≤ b) :
    fullResistance (physicalTrimmingRadius ell b) =
      2 * Real.arctan (Real.sqrt (b ^ 2 - ell ^ 2) / ell) := by
  have hs : Real.sinh (physicalTrimmingRadius ell b) =
      Real.sqrt (b ^ 2 - ell ^ 2) / ell := by
    apply (eq_div_iff hell.ne').mpr
    simpa only [mul_comm] using physical_trimmed_half_area_eq ell b hell hb
  rw [fullResistance_eq_primitive]
  unfold resistancePrimitive
  rw [Real.sinh_neg, Real.arctan_neg, hs]
  ring

theorem physical_trimmed_conductance (ell b : ℝ) (hell : 0 < ell) (hb : ell ≤ b) :
    conductance ell (physicalTrimmingRadius ell b) =
      ell / (2 * Real.arctan (Real.sqrt (b ^ 2 - ell ^ 2) / ell)) := by
  unfold conductance
  rw [fullResistance_at_physical_trimming ell b hell hb]

end WP.V5.Stage1.FermiCollar
