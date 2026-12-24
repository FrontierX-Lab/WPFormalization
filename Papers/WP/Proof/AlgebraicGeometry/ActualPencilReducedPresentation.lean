import Papers.WP.Proof.AlgebraicGeometry.ActualPencilSimultaneousGenerator

/-! A monic presentation after reduction modulo a polynomial. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Polynomial Module

namespace WP.AlgebraicGeometry.MarkedCurves.PencilTangent

open PencilGrad PencilGrad.Table

variable {R K ι : Type} [CommRing R] [Field K] [Fintype ι] [DecidableEq ι]
    {w : ι → ℕ} {o : ι}



open PencilGrad.Table.Carrier
open scoped TensorProduct

variable {c : Table w K} (h : Good o c)
local notation "B" => Carrier h (affine K)

theorem reduced_presentation [IsAlgClosed K]
    (hb : ∀ x : K, Nonempty (PowerBasis K (Carrier h (atValue x))))
    {d : K[X]} (hd : d ≠ 0) [Nontrivial (K[X] ⧸ Ideal.span {d})] :
    ∃ p : (K[X] ⧸ Ideal.span {d})[X], p.Monic ∧
      Nonempty (AdjoinRoot p ≃ₐ[K[X] ⧸ Ideal.span {d}] ((K[X] ⧸ Ideal.span {d}) ⊗[K[X]] B)) := by
  obtain ⟨u, hu⟩ := exists_power_det h hb hd
  let S := K[X] ⧸ Ideal.span {d}
  let b := numbered h (affine K)
  let v (i : Fin (Fintype.card ι)) := u ^ i.val
  let z (i : Fin (Fintype.card ι)) := (1 : S) ⊗ₜ[K[X]] v i
  have hdet : IsUnit ((b.baseChange S).det z) := by
    rw [actualBasisDet_baseChange b v]
    exact quotient_unit hd hu
  obtain ⟨hInd,hSpan⟩ := ((b.baseChange S).is_basis_iff_det).mpr hdet
  let a : PowerBasis S (S ⊗[K[X]] B) :=
    { gen := (1 : S) ⊗ₜ[K[X]] u
      dim := Fintype.card ι
      basis := Basis.mk hInd hSpan.ge
      basis_eq_pow := fun i => by
        rw [Basis.mk_apply]
        change ((1 : S) ⊗ₜ[K[X]] (u ^ i.val)) = ((1 : S) ⊗ₜ[K[X]] u) ^ i.val
        simp }
  obtain ⟨e, _⟩ := actualPowerBasisAdjoinRootEquiv a
  exact ⟨a.minpolyGen, a.minpolyGen_monic, ⟨e⟩⟩

end WP.AlgebraicGeometry.MarkedCurves.PencilTangent
