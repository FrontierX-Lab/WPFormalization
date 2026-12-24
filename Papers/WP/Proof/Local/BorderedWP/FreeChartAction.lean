import Papers.WP.Proof.Local.BorderedWP.AuxiliaryFamily

/-! On a torsion-free marking class group, the finite stabilizers of the
ordinary fixed-length WP charts vanish, including at points off the chosen
chart centres. The original local measure formula then has unit weight. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set MeasureTheory
open scoped ENNReal

namespace WP.V5.Local.BorderedWP

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.FN

variable {R : CofiniteSurfaceGroup} {n g : ℕ} {P : PeripheralSystem R.val n}
  {D : ReferencePants R P g} {L : Fin n → ℝ}
  {F : ClassicalFNCoordinates D L} {M : WPSource.GeometricMarkingGroup P}
  {C : InversePrecompositionAction P L M} {μ : Measure (Moduli P L)}
  (O : OrbifoldMeasureCharts P F M C μ)
  (hTF : ∀ a : WPSource.MappingClass P M, IsOfFinOrder a → a = 1)

include O hTF

private theorem chart_mover_eq_one (i : ℕ) (a : WPSource.MappingClass P M)
    {x y : MarkedClass P L} (hx : x ∈ O.domain i) (hy : y ∈ O.domain i)
    (ha : move P L C a x = y) : a = 1 := by
  let K := actualStabilizer P L C (O.centre i)
  have hK : a ∈ K := by
    by_contra hne
    exact Set.disjoint_left.mp (O.separated i a hne) ⟨x,hx,ha⟩ hy
  let _ := O.stabilizer_finite i
  exact hTF a (K.subtype.isOfFinOrder (isOfFinOrder_of_finite (⟨a,hK⟩ : K)))

/-- Each existing chart's forgetful map is injective on that chart domain.
This is a local statement for the original full marking orbit quotient. -/
theorem forgetMarking_injOn_of_torsionFree (i : ℕ) :
    Set.InjOn (forgetMarking P L) (O.domain i) := by
  intro x hx y hy h
  obtain ⟨a,ha⟩ := (C.orbit_fibres x y).mp h
  rw [chart_mover_eq_one O hTF i a hx hy ha] at ha
  let _ := C.action
  change (1 : WPSource.MappingClass P M) • x = y at ha
  exact (one_smul _ _).symm.trans ha

/-- Every marked point has trivial stabilizer under the actual action.
Local separation gives finiteness on a chart, and the chart cover and orbit
fibre law extend the conclusion to its entire orbit. -/
theorem actualStabilizer_eq_bot_of_torsionFree (x : MarkedClass P L) :
    actualStabilizer P L C x = ⊥ := by
  let _ := C.action
  have hCover : forgetMarking P L x ∈ ⋃ i, forgetMarking P L '' O.domain i := by
    rw [O.cover]
    exact mem_univ _
  obtain ⟨i,y,hy,hxy⟩ := mem_iUnion.mp hCover
  obtain ⟨a,ha⟩ := (C.orbit_fibres y x).mp hxy
  change a • y = x at ha
  apply le_antisymm _ bot_le
  intro b hb
  rw [Subgroup.mem_bot]
  change b • x = x at hb
  have hfix : move P L C (a⁻¹ * b * a) y = y := by
    change (a⁻¹ * b * a) • y = y
    rw [mul_smul,mul_smul,ha,hb,←ha,inv_smul_smul]
  have hOne := chart_mover_eq_one O hTF i (a⁻¹ * b * a) hy hy hfix
  simpa only [mul_assoc,mul_one,mul_inv_cancel,mul_inv_cancel_left]
    using congrArg (fun d : WPSource.MappingClass P M => a * d * a⁻¹) hOne

/-- With trivial fibre stabilizers, the existing full WP chart formula
is the pushforward of the marked FN measure with coefficient exactly one. -/
theorem measure_eq_chart_of_torsionFree (i : ℕ) :
    μ.restrict (forgetMarking P L '' O.domain i) =
      ((markedFNMeasure F).restrict (O.domain i)).map (forgetMarking P L) := by
  rw [O.measure_eq i,actualStabilizer_eq_bot_of_torsionFree O hTF,
    Subgroup.card_bot,Nat.cast_one,inv_one,one_smul]

end WP.V5.Local.BorderedWP
