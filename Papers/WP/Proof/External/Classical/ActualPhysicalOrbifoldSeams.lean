import Papers.WP.Proof.External.Classical.ActualMarkedMeasuresOnCommonQuotient

/-! Apply the trace-network partitions to the actual fixed-boundary
orbifold charts on the original marked representations. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.V5.Local.BorderedWP
open Set MeasureTheory WP.V5.GenuineChildCut WP.V5.GenuineChildCut.FourCusp
open WP.V5.Local.Representation WP.V5.Local.FN WP.V5.Local.Joint WP.V5.Local.Statements
open WP.External.HyperbolicPacking WP.V5.Local.WPSource WP.External.TopPairing

variable {R : CofiniteSurfaceGroup}

private def sameChart {K X : Type} [Group K] [MulAction K X] [MeasurableSpace X]
    {μ ν : Measure X} {H : Subgroup K} {m : ℕ} (h : μ = ν)
    (S : SeamChart μ H m) : SeamChart ν H m where
  coord := S.coord
  measure := h ▸ S.measure
  positive := S.positive
  sheets := S.sheets
  shift := S.shift
  twist := S.twist

section Torus
variable {P : PeripheralSystem R.val 1} {D : ReferencePants R P 1}
    {L : Fin 1 → ℝ} {M : GeometricMarkingGroup P}
    (C : BorderedWP.InversePrecompositionAction P L M)
    (F : BorderedWP.ClassicalFNCoordinates D L) {ν : Measure (Moduli P L)}

local notation "K" => MappingClass P M

theorem torus_orbifold_seams (O : BorderedWP.OrbifoldMeasureCharts P F M C ν)
    (hL : 0 ≤ L 0) (i : Fin (pantsDimension 1 1))
    {H : Subgroup K} (T : FullSeamTwist (D := D) C i H 2)
    {N : K ⧸ H → K ⧸ H → Prop} (I : SeamIncidence N)
    {a b c} (ht : Triangle N a b c)
    {l₀ : K ⧸ H → ℝ} (p₀ : ∀ v, 0 < l₀ v)
    (cusp : torusLocalLifts 0 (fun v => physicalCuspTrace (l₀ v)) N)
    (lift : ∀ p : BorderedWP.MarkedClass P L, torusLocalLifts (L 0)
      (fun v => physicalCuspTrace
        (seamCoordinates F i (BorderedWP.move P L C v.out⁻¹ p)).1) N) :
    OneHoledSeams ν (L 0) := by
  let _ := C.action
  obtain ⟨_, A, _⟩ := seamQuotient_of_charts C O
  exact oneHoledSeams_of_lifts A (fullSeamChart C F i rfl T) I ht hL p₀ cusp lift

end Torus

section Four
variable {P : PeripheralSystem R.val 4} {L : Fin 4 → ℝ} {M : GeometricMarkingGroup P}
    (C : BorderedWP.InversePrecompositionAction P L M)
    {D : Fin 3 → ReferencePants R P 0}
    (F : ∀ j, BorderedWP.ClassicalFNCoordinates (D j) L)
    {ν : Measure (Moduli P L)}

local notation "K" => MappingClass P M

theorem four_orbifold_seams (O : ∀ j, BorderedWP.OrbifoldMeasureCharts P (F j) M C ν)
    (hL : 0 ≤ L 0) (i : Fin (pantsDimension 0 4)) (H : Fin 3 → Subgroup K)
    (T : ∀ j, FullSeamTwist (D := D j) C i (H j) 1)
    {N : (Σ j, K ⧸ H j) → (Σ j, K ⧸ H j) → Prop}
    (I : SeamIncidence N) {a b c} (ht : Triangle N a b c)
    {l₀ : (Σ j, K ⧸ H j) → ℝ} (p₀ : ∀ v, 0 < l₀ v)
    (cusp : fourLocalLifts (fun _ => 0) Sigma.fst l₀ N)
    (lift : ∀ p : BorderedWP.MarkedClass P L, fourLocalLifts L Sigma.fst
      (fun v => (seamCoordinates (F v.1) i (BorderedWP.move P L C v.2.out⁻¹ p)).1) N) :
    FourMarkedSeams ν L := by
  let _ := C.action
  obtain ⟨_, A, _⟩ := seamQuotient_of_charts C (O 0)
  let S := fun j => sameChart (markedMeasure_eq_of_same_quotient (O j) (O 0))
    (fullSeamChart C (F j) i rfl (T j))
  exact fourMarkedSeams_of_lifts A H S I ht hL p₀ cusp lift

end Four
end WP.V5.Local.BorderedWP
