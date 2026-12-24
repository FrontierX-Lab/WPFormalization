import Papers.WP.Proof.Local.TupleIntegral.SourceWindowIdentity
import Papers.WP.Proof.Local.T0.CyclicPrimitiveWindowBound

/-! The actual cyclic branch: every frame sees at most the two primitive
generator orientations. No finite-area assumption or SL lift is used. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal BigOperators Classical
namespace WP.V5.Local.TupleAnnular
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Factorial
open WP.V5.Local.TupleIntegral WP.V5.Local.Factorial.InversionProof

theorem reframe_cyclic (Gamma : SurfaceGroup) (c : PSL2)
    (hGamma : Gamma.val.group = Subgroup.zpowers c) (h : PSL2) :
    (reframedSurface Gamma h).val.group = Subgroup.zpowers (h⁻¹ * c * h) := by
  ext a
  change h * a * h⁻¹ ∈ Gamma.val.group ↔ a ∈ Subgroup.zpowers (h⁻¹ * c * h)
  rw [hGamma]
  constructor
  · intro ha
    obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp ha
    apply Subgroup.mem_zpowers_iff.mpr
    refine ⟨m, ?_⟩
    have he := map_zpow (MulAut.conj h⁻¹).toMonoidHom c m
    change h⁻¹ * c ^ m * (h⁻¹)⁻¹ = (h⁻¹ * c * (h⁻¹)⁻¹) ^ m at he
    simp only [inv_inv] at he
    rw [hm] at he
    calc
      (h⁻¹ * c * h) ^ m = h⁻¹ * (h * a * h⁻¹) * h := he.symm
      _ = a := by group
  · intro ha
    obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp ha
    apply Subgroup.mem_zpowers_iff.mpr
    refine ⟨m, ?_⟩
    have he := map_zpow (MulAut.conj h).toMonoidHom (h⁻¹ * c * h) m
    change h * ((h⁻¹ * c * h) ^ m) * h⁻¹ = (h * (h⁻¹ * c * h) * h⁻¹) ^ m at he
    have hc : h * (h⁻¹ * c * h) * h⁻¹ = c := by group
    rw [hm, hc] at he
    exact he.symm

theorem primitiveConfiguration_cyclic_cap (Gamma : SurfaceGroup) (R : ℝ)
    (c : PSL2) (hGamma : Gamma.val.group = Subgroup.zpowers c) :
    (primitiveConfigurationExact Gamma R).atoms.card ≤ 2 := by
  have hc : c ∈ Gamma.val.group := hGamma ▸ Subgroup.mem_zpowers c
  have hcyclic : ∀ a ∈ WP.V5.RootedHolonomy.primitiveWindow Gamma.val.group R,
      a ∈ Subgroup.zpowers c := by
    intro a ha
    exact hGamma ▸ ha.1.1
  have hb := (WP.V5.RootedHolonomy.primitiveWindow_card_le_two_of_cyclic
    Gamma.val.group R c hc hcyclic).2
  change (BallBorel.finite_primitiveWindow Gamma.val.group R).toFinset.card ≤ 2
  rw [← Set.ncard_eq_toFinset_card _ (BallBorel.finite_primitiveWindow Gamma.val.group R)]
  exact hb

theorem frameConfiguration_cyclic_cap (Gamma : SurfaceGroup) (R : ℝ)
    (c : PSL2) (hGamma : Gamma.val.group = Subgroup.zpowers c)
    (fr : FrameBundle Gamma) : (frameConfiguration Gamma R fr).atoms.card ≤ 2 := by
  refine Quotient.inductionOn fr ?_
  intro h
  exact primitiveConfiguration_cyclic_cap (reframedSurface Gamma h) R
    (h⁻¹ * c * h) (reframe_cyclic Gamma c hGamma h)

theorem orderedFactorialMeasure_eq_zero_of_card_lt (q : Configuration PSL2)
    (j : ℕ) (hj : q.atoms.card < j) : orderedFactorialMeasure q j = 0 := by
  apply Measure.measure_univ_eq_zero.mp
  rw [orderedFactorialMeasure_univ, Nat.descFactorial_of_lt hj, Nat.cast_zero]

theorem cyclic_orderedFactorialMeasure_eq_zero (Gamma : SurfaceGroup) (R : ℝ)
    (c : PSL2) (hGamma : Gamma.val.group = Subgroup.zpowers c)
    (fr : FrameBundle Gamma) (j : ℕ) (hj : 2 < j) :
    orderedFactorialMeasure (frameConfiguration Gamma R fr) j = 0 :=
  orderedFactorialMeasure_eq_zero_of_card_lt _ j
    (lt_of_le_of_lt (frameConfiguration_cyclic_cap Gamma R c hGamma fr) hj)

end WP.V5.Local.TupleAnnular
