import Papers.WP.Proof.Topology.Clutching.CircleWindingAlgebra

noncomputable section
namespace WP.CircleLift
open Set Topology

/-- The actual radial projection of a nonzero complex number to the unit circle. -/
def phase (z : ℂ) (hz : z ≠ 0) : Circle :=
  ⟨z / (‖z‖ : ℂ), by
    change z / (‖z‖ : ℂ) ∈ Metric.sphere 0 1
    rw [mem_sphere_zero_iff_norm,norm_div,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (norm_nonneg z),div_self (norm_ne_zero_iff.mpr hz)]⟩

lemma phase_coe (z : ℂ) (hz : z ≠ 0) : (phase z hz : ℂ) = z / (‖z‖ : ℂ) := rfl

lemma phase_of_circle (z : Circle) : phase z z.coe_ne_zero = z := by
  apply Circle.ext
  simp [phase_coe]

lemma phase_mul (z w : ℂ) (hz : z ≠ 0) (hw : w ≠ 0) :
    phase (z*w) (mul_ne_zero hz hw) = phase z hz * phase w hw := by
  apply Circle.ext
  simp only [phase_coe,Circle.coe_mul,norm_mul,Complex.ofReal_mul]
  exact mul_div_mul_comm _ _ _ _

lemma phase_inv (z : ℂ) (hz : z ≠ 0) : phase z⁻¹ (inv_ne_zero hz) = (phase z hz)⁻¹ := by
  apply Circle.ext
  simp only [phase_coe,Circle.coe_inv,norm_inv,Complex.ofReal_inv,inv_div_inv,inv_div]

lemma phase_div (z w : ℂ) (hz : z ≠ 0) (hw : w ≠ 0) :
    phase (z/w) (div_ne_zero hz hw) = phase z hz / phase w hw := by
  apply Circle.ext
  simp only [phase_coe,Circle.coe_div,norm_div,Complex.ofReal_div]
  exact div_div_div_comm _ _ _ _

/-- Radial projection of an arbitrary genuine continuous nowhere-zero complex function. -/
def phaseMap {X : Type*} [TopologicalSpace X] (f : C(X,ℂ)) (hf : ∀ x, f x ≠ 0) : C(X,Circle) where
  toFun x := phase (f x) (hf x)
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact f.continuous.div (Complex.continuous_ofReal.comp f.continuous.norm)
      (fun x => Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (hf x)))

lemma phaseMap_apply {X : Type*} [TopologicalSpace X] (f : C(X,ℂ)) (hf : ∀ x, f x ≠ 0) (x : X) :
    phaseMap f hf x = phase (f x) (hf x) := rfl

end WP.CircleLift
