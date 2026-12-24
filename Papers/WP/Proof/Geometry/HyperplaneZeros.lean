import Papers.WP.Proof.Geometry.HyperplaneSections
import Mathlib.Analysis.Analytic.Order

noncomputable section
namespace WP.Geometry.ProjectiveLineBundle
open WP.Geometry.ProjectiveNodal OnePoint Set Topology
open OnePointMobiusTopology
open scoped Manifold ContDiff

def standardLinearForm (a b : ℂ) : (ℂ × ℂ) →L[ℂ] ℂ :=
  a • ContinuousLinearMap.fst ℂ ℂ ℂ+b • ContinuousLinearMap.snd ℂ ℂ ℂ

@[simp] theorem standardLinearForm_apply (a b : ℂ) (v : ℂ × ℂ) :
    standardLinearForm a b v=a*v.1+b*v.2 := rfl

/-- Zero of a restricted linear form is the literal kernel-incidence condition. -/
theorem ambientFormSection_eq_zero_iff_kernel (A : (ℂ × ℂ) →L[ℂ] ℂ) (p : PLine) :
    ambientFormSection A p=0 ↔ tautologicalLine p≤A.ker := by
  constructor
  · intro h v hv
    have he := congrArg (fun L : HyperplaneFiber p => L ⟨v,hv⟩) h
    exact he
  · intro h
    apply ContinuousLinearMap.ext
    intro v
    exact h v.property

theorem ambientFormSection_eq_zero_iff_coordinate (A : (ℂ × ℂ) →L[ℂ] ℂ)
    (i : Bool) (p : PLine) (hp : p∈(lineChart i).source) :
    ambientFormSection A p=0 ↔ A (patchVector i (lineChart i p))=0 := by
  have h := ambientFormSection_coordinate A i p hp
  constructor
  · intro hz
    rw [hz,map_zero] at h
    exact h.symm
  · intro hz
    apply (hyperplaneFiberEquiv i p hp).injective
    rw [map_zero,h,hz]

@[simp] theorem standardSection_finite_zero_iff (a b z : ℂ) :
    ambientFormSection (standardLinearForm a b) (z:PLine)=0 ↔ a*z+b=0 := by
  rw [ambientFormSection_eq_zero_iff_coordinate _ false _ (finite_mem_chart z)]
  change standardLinearForm a b (patchVector false (lineChart false (pointPatch false z)))=0 ↔ _
  simp [lineChart_pointPatch,patchVector]

theorem infinity_mem_inverse_chart : (∞:PLine)∈(lineChart true).source := by
  rw [lineChart_source,pointPatch_range_inverse]
  exact OnePoint.infty_ne_coe _

@[simp] theorem lineChart_inverse_infinity : lineChart true (∞:PLine)=0 := by
  have he : pointPatch true 0=(∞:PLine) := by simp [pointPatch]
  rw [←he,lineChart_pointPatch]

@[simp] theorem standardSection_infinity_zero_iff (a b : ℂ) :
    ambientFormSection (standardLinearForm a b) (∞:PLine)=0 ↔ a=0 := by
  rw [ambientFormSection_eq_zero_iff_coordinate _ true _ infinity_mem_inverse_chart]
  simp [lineChart_inverse_infinity,patchVector]

/-- A nonconstant linear form has precisely its actual finite projective zero. -/
theorem standardSection_zero_iff_finite (a b : ℂ) (ha : a≠0) (p : PLine) :
    ambientFormSection (standardLinearForm a b) p=0 ↔ p=((-b/a:ℂ):PLine) := by
  cases p using OnePoint.rec with
  | infty => simp [ha]
  | coe z =>
    rw [standardSection_finite_zero_iff,OnePoint.coe_eq_coe]
    constructor
    · intro h
      apply (eq_div_iff ha).mpr
      linear_combination h
    · intro h
      rw [h]
      field_simp
      ring

/-- The second coordinate form has exactly the actual point at infinity as its zero. -/
theorem standardSection_zero_iff_infinity (b : ℂ) (hb : b≠0) (p : PLine) :
    ambientFormSection (standardLinearForm 0 b) p=0 ↔ p=(∞:PLine) := by
  cases p using OnePoint.rec <;> simp [hb]

theorem standardSection_finite_order_one (a b : ℂ) (ha : a≠0) :
    analyticOrderAt (fun z : ℂ => a*z+b) (-b/a)=1 := by
  apply AnalyticAt.analyticOrderAt_eq_one_of_zero_deriv_ne_zero
  · fun_prop
  · field_simp
    ring
  · have h : HasDerivAt (fun z : ℂ => a*z+b) a (-b/a) := by
      simpa using ((hasDerivAt_id (-b/a)).const_mul a).add_const b
    rw [h.deriv]
    exact ha

/-- In the inverse chart the infinity zero of the second coordinate form has
analytic multiplicity one, with its original coefficient b. -/
theorem standardSection_infinity_order_one (b : ℂ) (hb : b≠0) :
    analyticOrderAt (fun w : ℂ => b*w) 0=1 := by
  apply AnalyticAt.analyticOrderAt_eq_one_of_zero_deriv_ne_zero
  · fun_prop
  · simp
  · have h : HasDerivAt (fun w : ℂ => b*w) b 0 := by
      simpa using (hasDerivAt_id (0:ℂ)).const_mul b
    rw [h.deriv]
    exact hb

end WP.Geometry.ProjectiveLineBundle
