import Papers.WP.Proof.AlgebraicGeometry.ActualComplexFibreEnergyIntegral

/-! Localized fibre integrals can omit charts in the flat region. The
omitted region may depend on the fibre, as happens at a node. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Filter MeasureTheory Set Metric InnerProductSpace
open scoped ContDiff Topology Real

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Pieces.Moving

namespace FibreIntegral

namespace Relative

variable {ι κ V : Type} [Fintype ι] [Fintype κ] [AddCommGroup V] [Module ℝ V]
    {K : Plane.Cover κ} (T : Plane.Tests K V) (s t : V)
    {Ω : κ → ℂ → ℝ} (hΩ : ∀ j, Continuous (Ω j))

theorem partial_integral (e : ι ↪ κ) {f : κ → ℂ → ℝ}
    (hz : ∀ j ∉ Set.range e, ∀ z, z ∈ tsupport (K.weight j j) → f j z = 0) :
    K.integral f = ∑ i, ∫ z, K.weight (e i) (e i) z * f (e i) z := by
  classical
  let L (j : κ) := ∫ z, K.weight j j z * f j z
  have he : (∑ j ∈ Finset.univ.image e, L j) = ∑ i, L (e i) :=
    Finset.sum_image e.injective.injOn
  change ∑ j, L j = ∑ i, L (e i)
  rw [← he]
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro j _ hj
  have he' : j ∉ Set.range e := by simpa [Finset.mem_image] using hj
  have hh : (fun z => K.weight j j z * f j z) = 0 := by
    funext z
    by_cases h : z ∈ tsupport (K.weight j j)
    · simp [hz j he' z h]
    · simp [(notMem_tsupport_iff_eventuallyEq.mp h).self_of_nhds]
  rw [show L j = ∫ z, K.weight j j z * f j z from rfl, hh]
  exact integral_zero _ _

theorem flat_height (hn : ∀ i z, 0 ≤ K.weight i i z) (e : ι ↪ κ)
    (hz : ∀ j ∉ Set.range e, ∀ z, z ∈ tsupport (K.weight j j) →
      Ω j z = 0 ∧ hessian Radial.J (T.value t j) 1 Complex.I z = 0) :
    (T.energy hΩ).height s t =
      (∑ i, ∫ z, K.weight (e i) (e i) z * (T.value t (e i) z * Ω (e i) z)) +
      ∑ i, ∫ z, K.weight (e i) (e i) z * (T.value s (e i) z * T.residual Ω t (e i) z) := by
  rw [Energy.height, T.test hΩ hn]
  apply congrArg₂ (· + ·)
  · change K.integral (fun j z => T.value t j z * Ω j z) = _
    apply partial_integral e
    intro j hj z h
    exact mul_eq_zero_of_right _ (hz j hj z h).1
  · apply partial_integral e
    intro j hj z h
    obtain ⟨ha, hb⟩ := hz j hj z h
    simp [Plane.Tests.residual, ha, hb]

end Relative

end FibreIntegral

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Pieces.Moving
