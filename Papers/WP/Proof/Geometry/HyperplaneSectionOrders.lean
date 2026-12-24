import Papers.WP.Proof.Geometry.HyperplaneZeros

noncomputable section
namespace WP.Geometry.ProjectiveLineBundle
open WP.Geometry.ProjectiveNodal OnePoint Set Topology
open scoped Manifold ContDiff

def sectionInPatch (A : (ℂ × ℂ) →L[ℂ] ℂ) (i : Bool) (z : ℂ) : ℂ :=
  hyperplaneChartCoefficient i (ambientFormSectionTotal A (pointPatch i z))

/-- The local function is the coordinate of the actual global section in its
actual Hom-bundle chart, rather than an independently specified polynomial. -/
theorem sectionInPatch_eq (A : (ℂ × ℂ) →L[ℂ] ℂ) (i : Bool) (z : ℂ) :
    sectionInPatch A i z=A (patchVector i z) := by
  have hp : pointPatch i z∈(lineChart i).source := by rw [lineChart_source];exact ⟨z,rfl⟩
  rw [sectionInPatch,hyperplaneChartCoefficient_eq i _ hp]
  change hyperplaneFiberEquiv i (pointPatch i z) hp (ambientFormSection A (pointPatch i z))=_
  rw [ambientFormSection_coordinate A i _ hp,lineChart_pointPatch]

@[simp] theorem sectionInPatch_finite (a b z : ℂ) :
    sectionInPatch (standardLinearForm a b) false z=a*z+b := by
  simp [sectionInPatch_eq,patchVector]

@[simp] theorem sectionInPatch_inverse (a b z : ℂ) :
    sectionInPatch (standardLinearForm a b) true z=a+b*z := by
  simp [sectionInPatch_eq,patchVector]

theorem actualSection_finite_order_one (a b : ℂ) (ha : a≠0) :
    analyticOrderAt (sectionInPatch (standardLinearForm a b) false) (-b/a)=1 := by
  have he : sectionInPatch (standardLinearForm a b) false=(fun z : ℂ => a*z+b) :=
    funext (sectionInPatch_finite a b)
  rw [he]
  exact standardSection_finite_order_one a b ha

theorem actualSection_infinity_order_one (b : ℂ) (hb : b≠0) :
    analyticOrderAt (sectionInPatch (standardLinearForm 0 b) true) 0=1 := by
  have he : sectionInPatch (standardLinearForm 0 b) true=(fun z : ℂ => b*z) := by
    funext z
    simp
  rw [he]
  exact standardSection_infinity_order_one b hb

theorem standardLinearForm_coefficients (A : (ℂ × ℂ) →L[ℂ] ℂ) :
    standardLinearForm (A (1,0)) (A (0,1))=A := by
  apply ContinuousLinearMap.ext
  intro v
  have hv : v=v.1 • ((1,0):ℂ × ℂ)+v.2 • ((0,1):ℂ × ℂ) := by ext <;> simp
  calc
    standardLinearForm (A (1,0)) (A (0,1)) v = v.1*A (1,0)+v.2*A (0,1) := by
      rw [standardLinearForm_apply]
      ring
    _ = A (v.1 • ((1,0):ℂ × ℂ)+v.2 • ((0,1):ℂ × ℂ)) := by
      rw [map_add,_root_.map_smul,_root_.map_smul]
      rfl
    _ = A v := congrArg A hv.symm

/-- Every nonzero ambient linear form defines a global analytic O(1) section
with exactly one projective zero and actual local analytic multiplicity one.
This asserts a zero and its local order, not a preassigned Chern number. -/
theorem ambientFormSection_unique_simple_zero (A : (ℂ × ℂ) →L[ℂ] ℂ) (hA : A≠0) :
    ∃ (p : PLine) (i : Bool) (z : ℂ), p=pointPatch i z ∧
      (∀ q : PLine, ambientFormSection A q=0 ↔ q=p) ∧
      analyticOrderAt (sectionInPatch A i) z=1 := by
  let a := A (1,0)
  let b := A (0,1)
  have he : standardLinearForm a b=A := standardLinearForm_coefficients A
  by_cases ha : a=0
  · have hb : b≠0 := by
      intro hb
      apply hA
      rw [←he,ha,hb]
      apply ContinuousLinearMap.ext
      intro v
      change 0*v.1+0*v.2=0
      ring
    rw [ha] at he
    refine ⟨∞,true,0,?_,?_,?_⟩
    · simp [pointPatch]
    · intro q
      rw [←he]
      exact standardSection_zero_iff_infinity b hb q
    · rw [←he]
      exact actualSection_infinity_order_one b hb
  · refine ⟨((-b/a:ℂ):PLine),false,-b/a,rfl,?_,?_⟩
    · intro q
      rw [←he]
      exact standardSection_zero_iff_finite a b ha q
    · rw [←he]
      exact actualSection_finite_order_one a b ha

theorem ambientFormSection_unique_zero (A : (ℂ × ℂ) →L[ℂ] ℂ) (hA : A≠0) :
    ∃! p : PLine, ambientFormSection A p=0 := by
  obtain ⟨p,i,z,hp,hzero,horder⟩ := ambientFormSection_unique_simple_zero A hA
  exact ⟨p,(hzero p).mpr rfl,fun q hq => (hzero q).mp hq⟩

end WP.Geometry.ProjectiveLineBundle
