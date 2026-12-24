import Papers.WP.Proof.AlgebraicGeometry.ActualPencilGradedFree
import Papers.WP.Proof.AlgebraicGeometry.ActualPencilBoundedCoordinates

/-! The expected tangent dimension of the weighted pencil algebra. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Polynomial Module

namespace WP.AlgebraicGeometry.MarkedCurves.PencilTangent

variable {K ι : Type} [Field K]

variable {B : Type} [CommRing B] [Algebra K[X] B] [Algebra K B] [IsScalarTower K K[X] B]
    {d : K[X]} (hd : d.Monic) (D : Denominator K[X] B d)

section

variable [Fintype ι] {b : Basis (Option ι) K[X] B} (ho : b none = 1)
    {w : Option ι → ℕ} (h : Weighted w b)
    (hw : ∀ i, i ≠ none → 1 ≤ w i) (hb : ∀ i, w i ≤ 2)

include hd D ho h hw hb in
theorem bounded_dimension :
    finrank K (bounded w b) = finrank K (Deformations K[X] B) +
      ∑ i : ι × Option ι, (w (some i.1) + 1 - w i.2) := by
  let f := (delta K[X] B).restrictScalars K
  let P := boundedChanges b ho w
  have hf (x : changes K[X] B) : f x ∈ bounded w b ↔ x ∈ P := by
    rw [change_iff]
    exact h.detects _
  have hs (c : cycles K[X] B) : ∃ x, c - f x ∈ bounded w b :=
    h.cycle_representative hd D ho hw hb c
  have H := interval_quotient f P (bounded w b) (delta_injective D.injective) hf hs
  change finrank K (Deformations K[X] B) + finrank K P = _ at H
  rw [← H]
  exact congrArg (_ + ·) (interval_dim _ _ _)

end

open PencilGrad

theorem change_count (m g : ℕ) :
    (∑ i : (Fin m ⊕ Fin g) × Primitive m g, (weight m g (some i.1) + 1 - weight m g i.2)) =
      m * (2 + m) + g * (3 + (m * 2 + g)) := by
  rw [Fintype.sum_prod_type, Fintype.sum_sum_type]
  simp [Fintype.sum_option, Fintype.sum_sum_type, weight]

theorem weight_count (m g : ℕ) :
    (∑ i, weight m g i) = m + 2 * g := by
  rw [Fintype.sum_option, Fintype.sum_sum_type]
  simp [weight]
  ring

section
variable {S A : Type} [CommRing S] [CommRing A]
    [Algebra K S] [Algebra K A] [Algebra K[X] S] [Algebra K[X] A] [Algebra S A]
    [IsScalarTower K K[X] S] [IsScalarTower K K[X] A]
    [IsScalarTower K S A] [IsScalarTower K[X] S A]
    [Module.Free S A] [Module.Finite S A] [Module.Finite K S] [Nontrivial S]
    (Q : Reduction K[X] B S A d) {p : S[X]} (hp : p.Monic) (e : AdjoinRoot p ≃ₐ[S] A)

include hd D Q hp e in
/-- The count separates the variation of the equation from all changes of frame.
The hypotheses on the reduction only concern the finite discriminant fibre. -/
theorem weighted_dimension {m g : ℕ} {b : Basis (Primitive m g) K[X] B}
    (ho : b none = 1) (h : Weighted (weight m g) b) :
    finrank K (bounded (weight m g) b) =
      2 * (m + 2 * g) + (m * (2 + m) + g * (3 + (m * 2 + g))) := by
  have hw : ∀ i, i ≠ none → 1 ≤ weight m g i := by
    rintro (_ | (_ | _)) hi <;> simp [weight] at *
  have hb : ∀ i, weight m g i ≤ 2 := by
    rintro (_ | (_ | _)) <;> simp [weight]
  have : Module.Free K[X] B := Module.Free.of_basis b
  rw [bounded_dimension hd D ho h hw hb, infinitesimal_dimension Q D hp e,
    h.trace_dimension hd D, weight_count, change_count]

end

end WP.AlgebraicGeometry.MarkedCurves.PencilTangent
