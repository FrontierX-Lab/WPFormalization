import Mathlib.Topology.Covering.AddCircle
import Mathlib.Topology.Instances.AddCircle.Real
import Mathlib.Tactic.Ring

/-! The real arclength of a lifted cuff comparison is determined by
its circle map and the action of the exact named primitive. -/

noncomputable section
set_option autoImplicit false

namespace WP.V5.Stage1.DisjointCarriers.PrescribedGraphFrames

/-- A continuous lift of an affine angular map has a single real phase. -/
theorem moving_cuff_affine_of_angular (L v b : ℝ)
    (f : ℝ → ℝ) (hf : Continuous f)
    (hAngular : ∀ t, (f t : AddCircle L) = ((v * t + b : ℝ) : AddCircle L)) :
    ∀ t, f t = v * t + f 0 := by
  let p : ℝ → AddCircle L := (↑)
  let g (t : ℝ) := v * t + f 0
  have hg : Continuous g := (continuous_const.mul continuous_id).add continuous_const
  have hStart : p (f 0) = p b := by
    simpa only [mul_zero, zero_add] using hAngular 0
  have hProj : p ∘ f = p ∘ g := by
    funext t
    change p (f t) = p (v * t + f 0)
    rw [show p (f t) = p (v * t + b) from hAngular t]
    change ((v * t + b : ℝ) : AddCircle L) = ((v * t + f 0 : ℝ) : AddCircle L)
    rw [AddCircle.coe_add, AddCircle.coe_add]
    exact congrArg (fun a : AddCircle L => ((v * t : ℝ) : AddCircle L) + a) hStart.symm
  have hBase : f 0 = g 0 := by simp [g]
  exact congrFun ((AddCircle.isCoveringMap_coe L).eq_of_comp_eq hf hg hProj 0 hBase)

/-- Matching the named generator eliminates the sign ambiguity of the
downstairs angular comparison, leaving the actual positive length ratio. -/
theorem moving_cuff_affine_of_angular_and_primitive (Ls Lt v b q : ℝ)
    (hs : 0 < Ls) (hq : q ≠ 0)
    (f : ℝ → ℝ) (hf : Continuous f)
    (hAngular : ∀ t, (f t : AddCircle Lt) = ((v * t + b : ℝ) : AddCircle Lt))
    (hPrimitive : f (q * Ls) = f 0 + q * Lt) :
    ∀ t, f t = (Lt / Ls) * t + f 0 := by
  have hAffine := moving_cuff_affine_of_angular Lt v b f hf hAngular
  have h := (hAffine (q * Ls)).symm.trans hPrimitive
  have hMul : v * Ls = Lt := by
    apply mul_left_cancel₀ hq
    calc
      q * (v * Ls) = (v * (q * Ls) + f 0) - f 0 := by ring
      _ = q * Lt := by rw [h]; ring
  have hv : v = Lt / Ls := (eq_div_iff hs.ne').mpr hMul
  simpa only [hv] using hAffine

end WP.V5.Stage1.DisjointCarriers.PrescribedGraphFrames
