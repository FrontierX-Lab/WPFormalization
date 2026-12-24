import Mathlib.Probability.Kernel.WithDensity

noncomputable section
set_option autoImplicit false
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace WP.V5.Local.SamplingCounting
universe u v
variable {A : Type u} {X : Type v} [MeasurableSpace A] [MeasurableSpace X]

/-- Pointwise finite measurable kernels are s-finite, even without a common
uniform mass bound. Normalize by 1+mass, then use a finite density. -/
theorem isSFiniteKernel_of_pointwiseFinite (k : Kernel A X)
    (hk : ∀ a, IsFiniteMeasure (k a)) : IsSFiniteKernel k := by
  let unit : Kernel A X :=
    { toFun := fun a => (k a univ+1)⁻¹ • k a
      measurable' := by
        apply Measure.measurable_of_measurable_coe
        intro s hs
        simp only [Measure.smul_apply, smul_eq_mul]
        exact ((k.measurable_coe MeasurableSet.univ).add_const 1).inv.mul (k.measurable_coe hs) }
  have hne (a : A) : k a univ+1 ≠ 0 := by simp
  have htop (a : A) : k a univ+1 ≠ ∞ := by
    let := hk a
    exact ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, by simp⟩
  let unitFinite : IsFiniteKernel unit := by
    refine ⟨1, ENNReal.one_lt_top, fun a => ?_⟩
    change (k a univ+1)⁻¹ * k a univ ≤ 1
    calc
      (k a univ+1)⁻¹ * k a univ ≤ (k a univ+1)⁻¹ * (k a univ+1) :=
        by gcongr; exact le_add_right le_rfl
      _ = 1 := ENNReal.inv_mul_cancel (hne a) (htop a)
  have hf : Measurable (Function.uncurry (fun a : A => fun _ : X => k a univ+1)) :=
    ((k.measurable_coe MeasurableSet.univ).comp measurable_fst).add_const 1
  have he : k = Kernel.withDensity unit (fun a _ => k a univ+1) := by
    ext a s hs
    rw [Kernel.withDensity_apply unit hf, MeasureTheory.withDensity_const]
    change k a s = ((k a univ+1) • ((k a univ+1)⁻¹ • k a)) s
    rw [smul_smul, ENNReal.mul_inv_cancel (hne a) (htop a), one_smul]
  rw [he]
  exact Kernel.IsSFiniteKernel.withDensity unit (fun a _ => htop a)

end WP.V5.Local.SamplingCounting
