import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.VectorBundle.Basic
import Mathlib.Geometry.Manifold.VectorBundle.Hom
import Mathlib.Geometry.Manifold.VectorBundle.Pullback

noncomputable section
namespace WP.Geometry.KernelCoordinateProbe

open Set Topology

def functional (a b : ℂ) : (ℂ × ℂ) →L[ℂ] ℂ :=
  a • ContinuousLinearMap.fst ℂ ℂ ℂ + b • ContinuousLinearMap.snd ℂ ℂ ℂ

@[simp] theorem functional_apply (a b : ℂ) (v : ℂ × ℂ) : functional a b v = a*v.1+b*v.2 := rfl

theorem functional_coefficients (A : (ℂ × ℂ) →L[ℂ] ℂ) :
    functional (A (1,0)) (A (0,1)) = A := by
  apply ContinuousLinearMap.ext
  intro v
  have hv : v = v.1 • ((1,0) : ℂ × ℂ) + v.2 • ((0,1) : ℂ × ℂ) := by ext <;> simp
  calc
    functional (A (1,0)) (A (0,1)) v = v.1*A (1,0)+v.2*A (0,1) := by
      rw [functional_apply]; ring
    _ = A (v.1 • ((1,0) : ℂ × ℂ) + v.2 • ((0,1) : ℂ × ℂ)) := by
      rw [map_add, map_smul, map_smul]; rfl
    _ = A v := congrArg A hv.symm

theorem coefficients_nonzero (A : (ℂ × ℂ) →L[ℂ] ℂ) (hA : Function.Surjective A) :
    A (1,0) ≠ 0 ∨ A (0,1) ≠ 0 := by
  by_contra h
  push Not at h
  obtain ⟨v, hv⟩ := hA 1
  have he := congrArg (fun L : (ℂ × ℂ) →L[ℂ] ℂ => L v) (functional_coefficients A)
  simp [h.1, h.2, hv] at he

def kernelEquivLeft (a b : ℂ) (ha : a ≠ 0) : (functional a b).ker ≃ₗ[ℂ] ℂ where
  toFun v := v.val.2
  invFun z := ⟨(-(b/a)*z,z), by
    change a*(-(b/a)*z)+b*z=0
    field_simp
    ring⟩
  left_inv v := by
    apply Subtype.ext
    apply Prod.ext
    · have hv : a*v.val.1+b*v.val.2=0 := v.property
      field_simp
      linear_combination -hv
    · rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def kernelContinuousEquivLeft (a b : ℂ) (ha : a ≠ 0) : (functional a b).ker ≃L[ℂ] ℂ :=
  (kernelEquivLeft a b ha).toContinuousLinearEquiv

variable {B : Type*} [TopologicalSpace B] (a b : B → ℂ)

/-- The genuine varying-kernel locus, with its original induced topology. -/
abbrev KernelTotal := {p : B × (ℂ × ℂ) // a p.1*p.2.1+b p.1*p.2.2=0}

abbrev LeftBase := {x : B // a x ≠ 0}
abbrev LeftTotal := {p : KernelTotal a b // a p.val.1 ≠ 0}

def leftCoordinates (p : LeftTotal a b) : LeftBase a × ℂ :=
  (⟨p.val.val.1,p.property⟩,p.val.val.2.2)

def leftInverse (q : LeftBase a × ℂ) : LeftTotal a b :=
  ⟨⟨(q.1.val, (-(b q.1.val/a q.1.val)*q.2,q.2)), by
    change a q.1.val * (-(b q.1.val/a q.1.val)*q.2)+b q.1.val*q.2=0
    have ha := q.1.property
    field_simp
    ring⟩,q.1.property⟩

omit [TopologicalSpace B] in
theorem leftCoordinates_leftInverse (q : LeftBase a × ℂ) :
    leftCoordinates a b (leftInverse a b q) = q := rfl

omit [TopologicalSpace B] in
theorem leftInverse_leftCoordinates (p : LeftTotal a b) :
    leftInverse a b (leftCoordinates a b p) = p := by
  apply Subtype.ext
  apply Subtype.ext
  change (p.val.val.1, (-(b p.val.val.1/a p.val.val.1)*p.val.val.2.2, p.val.val.2.2)) = p.val.val
  apply Prod.ext
  · rfl
  apply Prod.ext
  · have hp := p.val.property
    have ha := p.property
    change -(b p.val.val.1/a p.val.val.1)*p.val.val.2.2 = p.val.val.2.1
    field_simp
    linear_combination -hp
  · rfl

theorem continuous_leftCoordinates : Continuous (leftCoordinates a b) :=
  ((continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _).prodMk
    (continuous_snd.comp (continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val)))

theorem continuous_leftInverse (ha : Continuous a) (hb : Continuous b) :
    Continuous (leftInverse a b) := by
  have hc : Continuous (fun x : LeftBase a => -(b x.val/a x.val)) :=
    ((hb.comp continuous_subtype_val).div (ha.comp continuous_subtype_val) (fun x => x.property)).neg
  exact ((continuous_subtype_val.comp continuous_fst).prodMk
    (((hc.comp continuous_fst).mul continuous_snd).prodMk continuous_snd)).subtype_mk _ |>.subtype_mk _

/-- A joint homeomorphism of the actual kernel locus over a nonzero-coefficient chart. -/
def leftKernelHomeomorph (ha : Continuous a) (hb : Continuous b) :
    LeftTotal a b ≃ₜ LeftBase a × ℂ where
  toFun := leftCoordinates a b
  invFun := leftInverse a b
  left_inv := leftInverse_leftCoordinates a b
  right_inv := leftCoordinates_leftInverse a b
  continuous_toFun := continuous_leftCoordinates a b
  continuous_invFun := continuous_leftInverse a b ha hb

theorem leftKernelHomeomorph_actual (ha : Continuous a) (hb : Continuous b) (p : LeftTotal a b) :
    leftKernelHomeomorph a b ha hb p = (⟨p.val.val.1,p.property⟩,p.val.val.2.2) := rfl

theorem left_kernel_open (ha : Continuous a) : IsOpen {p : KernelTotal a b | a p.val.1 ≠ 0} :=
  isOpen_ne.preimage (ha.comp (continuous_fst.comp continuous_subtype_val))

def swapKernel : KernelTotal a b ≃ₜ KernelTotal b a where
  toFun p := ⟨(p.val.1,(p.val.2.2,p.val.2.1)), (add_comm _ _).trans p.property⟩
  invFun p := ⟨(p.val.1,(p.val.2.2,p.val.2.1)), (add_comm _ _).trans p.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := ((continuous_fst.comp continuous_subtype_val).prodMk
    ((continuous_snd.comp (continuous_snd.comp continuous_subtype_val)).prodMk
      (continuous_fst.comp (continuous_snd.comp continuous_subtype_val)))).subtype_mk _
  continuous_invFun := ((continuous_fst.comp continuous_subtype_val).prodMk
    ((continuous_snd.comp (continuous_snd.comp continuous_subtype_val)).prodMk
      (continuous_fst.comp (continuous_snd.comp continuous_subtype_val)))).subtype_mk _

abbrev RightTotal := {p : KernelTotal a b // b p.val.1 ≠ 0}

def rightKernelHomeomorph (ha : Continuous a) (hb : Continuous b) :
    RightTotal a b ≃ₜ LeftBase b × ℂ :=
  ((swapKernel a b).subtype (fun _ => Iff.rfl)).trans (leftKernelHomeomorph b a hb ha)

theorem rightKernelHomeomorph_actual (ha : Continuous a) (hb : Continuous b) (p : RightTotal a b) :
    rightKernelHomeomorph a b ha hb p = (⟨p.val.val.1,p.property⟩,p.val.val.2.1) := rfl

theorem right_kernel_open (hb : Continuous b) : IsOpen {p : KernelTotal a b | b p.val.1 ≠ 0} :=
  isOpen_ne.preimage (hb.comp (continuous_fst.comp continuous_subtype_val))

omit [TopologicalSpace B] in
theorem kernel_charts_cover (hnz : ∀ x, a x ≠ 0 ∨ b x ≠ 0) (p : KernelTotal a b) :
    a p.val.1 ≠ 0 ∨ b p.val.1 ≠ 0 := hnz p.val.1

omit [TopologicalSpace B] in
/-- The nontrivial scalar transition, from the y-coordinate chart to the x-coordinate chart. -/
theorem kernel_coordinate_transition (p : KernelTotal a b) (ha : a p.val.1 ≠ 0) :
    p.val.2.1 = -(b p.val.1/a p.val.1)*p.val.2.2 := by
  have hp := p.property
  field_simp
  linear_combination hp

theorem kernel_transition_continuous (ha : Continuous a) (hb : Continuous b) :
    ContinuousOn (fun x => -(b x/a x)) {x | a x ≠ 0 ∧ b x ≠ 0} :=
  (hb.continuousOn.div ha.continuousOn (fun _ h => h.1)).neg

section Analytic
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (a b : E → ℂ)
open scoped ContDiff

theorem kernel_transition_analytic (ha : ContDiff ℂ ω a) (hb : ContDiff ℂ ω b) :
    ContDiffOn ℂ ω (fun x => -(b x/a x)) {x | a x ≠ 0 ∧ b x ≠ 0} :=
  (hb.contDiffOn.div ha.contDiffOn (fun _ h => h.1)).neg

end Analytic

end WP.Geometry.KernelCoordinateProbe
