import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalUniformOrderStatistics

/-! The same original sorting map used for the physical order statistics is measurable
on the whole finite real sample space, including its measure-zero tie strata. -/

noncomputable section

set_option autoImplicit false

open Set MeasureTheory

namespace WP.V5.Brownian.MeasuredReroot

/-- Original finite real sample sorting is measurable, independently of whether
some genuine physical observations coincide. -/
theorem measurable_sortedOriginalUniformTimes (n : ℕ) :
    Measurable (sortedOriginalUniformTimes n) := by
  classical
  let V := Fin n → ℝ
  let f (σ : Equiv.Perm (Fin n)) (p : V) : V := p ∘ σ
  let E (σ : Equiv.Perm (Fin n)) : Set V := {p | Monotone (f σ p)}
  have hf (σ : Equiv.Perm (Fin n)) : Measurable (f σ) :=
    measurable_pi_iff.mpr fun i => measurable_pi_apply (σ i)
  have hE (σ : Equiv.Perm (Fin n)) : MeasurableSet (E σ) := by
    have h : E σ = ⋂ (i : Fin n) (j : Fin n) (_ : i ≤ j), {p | p (σ i) ≤ p (σ j)} := by
      ext p
      simp only [E, f, mem_ofPred_eq, mem_iInter]
      rfl
    rw [h]
    exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
      MeasurableSet.iInter fun _ =>
        measurableSet_le (measurable_pi_apply (σ i)) (measurable_pi_apply (σ j))
  intro A hA
  have heq : sortedOriginalUniformTimes n ⁻¹' A =
      ⋃ σ, E σ ∩ f σ ⁻¹' A := by
    ext p
    constructor
    · intro hp
      exact mem_iUnion.mpr ⟨Tuple.sort p, Tuple.monotone_sort p, hp⟩
    · intro hp
      obtain ⟨σ, hp, hA'⟩ := mem_iUnion.mp hp
      have hComp : f σ p = sortedOriginalUniformTimes n p :=
        (Tuple.comp_sort_eq_comp_iff_monotone (f := p) (σ := σ)).2 hp
      change f σ p ∈ A at hA'
      rwa [hComp] at hA'
  rw [heq]
  exact MeasurableSet.iUnion fun σ => (hE σ).inter (hf σ hA)

end WP.V5.Brownian.MeasuredReroot
