import Papers.WP.Proof.Analysis.Cohomology.RealTopCupComparison
import Papers.WP.Proof.Analysis.Cohomology.LowCohomology

/-! Degree-zero evaluation and actual representatives in the original real cup ring. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace WP.Geometry.ProjectiveCohomologyComputation
open ProjectiveDeRham ProjectiveWedge ProjectivePoincare ProjectiveRealCohomology
open ProjectiveH2Construction

local instance : Module ℝ realProjectiveDGA.evenCycles := Algebra.toModule

 def cycleConstantTerm : realProjectiveDGA.evenCycles →ₗ[ℝ] ℝ where
  toFun a := (scalarCoefficient (a.val.val.1.val false) 0).re
  map_add' _ _ := rfl
  map_smul' r _a := Complex.smul_re r _

 def constantTerm : RealProjectiveEvenCohomology →ₗ[ℝ] ℝ :=
  (realProjectiveDGA.evenBoundaries.restrictScalars ℝ).liftQ cycleConstantTerm (by
    rintro a ⟨b, hb⟩
    have h0 := congrArg (fun v : RealTotalForm => v.val.1) hb
    change (0 : atlasForms 0) = a.val.val.1 at h0
    change (scalarCoefficient (a.val.val.1.val false) 0).re = 0
    rw [← h0]
    rfl)

@[simp] theorem constantTerm_class (a : realProjectiveDGA.evenCycles) :
    constantTerm (realProjectiveDGA.evenClassMap a) =
      (scalarCoefficient (a.val.val.1.val false) 0).re := rfl

 theorem constantTerm_one : constantTerm 1 = 1 := rfl
 theorem constantTerm_curvature : constantTerm realCurvatureClass = 0 := rfl
 theorem realEvenPairing_one : realEvenPairing 1 = 0 := by
  change (ProjectiveStokes.projectiveIntegral 0).re = 0
  rw [map_zero, Complex.zero_re]

 theorem even_middle_zero (a : realProjectiveDGA.evenCycles) : a.val.val.2.1 = 0 := by
  have hh := congrArg (fun v : RealTotalForm => v.val.2.1) a.property.2
  change -a.val.val.2.1 = a.val.val.2.1 at hh
  have h2 : (2 : ℝ) • a.val.val.2.1 = 0 := by
    rw [two_smul]
    exact (congrArg (fun b : atlasForms 1 => b + a.val.val.2.1) hh.symm).trans (neg_add_cancel _)
  exact (smul_eq_zero.mp h2).resolve_left (by norm_num)

 theorem even_zero_component_constant (a : realProjectiveDGA.evenCycles) :
    a.val.val.1 = constantFunction (cycleConstantTerm a) := by
  have hd := congrArg (fun v : RealTotalForm => v.val.2.1) a.property.1
  change atlasDifferential 0 a.val.val.1 = 0 at hd
  have hr := congrArg (fun v : TotalForm => v.1) (real_total_fixed a.val)
  obtain ⟨r, hr⟩ := global_real_zero_constant a.val.val.1 hd hr
  have hc : cycleConstantTerm a = r := by
    change (scalarCoefficient (a.val.val.1.val false) 0).re = r
    rw [hr]
    rfl
  rw [hc]
  exact hr

 def evenTopComponent (a : realProjectiveDGA.evenCycles) : realAtlasForms 2 :=
  ⟨a.val.val.2.2, congrArg (fun v : TotalForm => v.2.2) (real_total_fixed a.val)⟩

 theorem even_representative_split (a : realProjectiveDGA.evenCycles) :
    a = cycleConstantTerm a • 1 + realTopCycle (evenTopComponent a) := by
  apply Subtype.ext
  apply Subtype.ext
  apply Prod.ext
  · change a.val.val.1 = cycleConstantTerm a • constantFunction 1 + 0
    rw [add_zero, even_zero_component_constant]
    apply Subtype.ext
    funext i
    apply Subtype.ext
    funext z
    apply zeroForm_ext_value
    change (cycleConstantTerm a : ℂ) = cycleConstantTerm a • (1 : ℂ)
    simp only [Complex.real_smul, mul_one]
  · apply Prod.ext
    · change a.val.val.2.1 = cycleConstantTerm a • (0 : atlasForms 1) + 0
      rw [smul_zero, add_zero, even_middle_zero]
    · change a.val.val.2.2 = cycleConstantTerm a • (0 : atlasForms 2) + a.val.val.2.2
      rw [smul_zero, zero_add]

end WP.Geometry.ProjectiveCohomologyComputation
