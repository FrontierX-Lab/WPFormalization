import Papers.WP.Proof.AlgebraicGeometry.ActualLocalMonogenicFromResidue
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.RingTheory.Localization.Away.Basic

/-! An original finite free algebra with a monogenic residue fibre is
monogenic on a genuine principal open of its original coefficient ring. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Polynomial TensorProduct
open scoped TensorProduct

namespace WP.AlgebraicGeometry

variable {R B : Type} [CommRing R] [CommRing B] [Algebra R B]

/-- The determinant of the actual scalar-extended family is exactly the
scalar extension of the original coefficient determinant. -/
theorem actualBasisDet_baseChange {I S : Type} [Fintype I] [DecidableEq I]
    [CommRing S] [Algebra R S] (b : Module.Basis I R B) (v : I → B) :
    (b.baseChange S).det (fun i => (1 : S) ⊗ₜ[R] v i) = algebraMap R S (b.det v) := by
  rw [Module.Basis.det_apply, Module.Basis.det_apply, RingHom.map_det]
  congr 1
  ext i j
  change (b.baseChange S).repr ((1 : S) ⊗ₜ[R] v j) i = algebraMap R S (b.repr (v j) i)
  rw [Module.Basis.baseChange_repr_tmul, Algebra.smul_def, mul_one]

set_option maxHeartbeats 1450000 in
-- The determinant opens are taken on the literal original finite free coefficient algebra.
/-- A power basis in an actual field fibre of a finite free algebra
lifts to a power basis on the principal open of its original power
determinant. The same element of the original algebra is retained. -/
theorem actualPowerBasis_exists_on_principalOpen {L : Type} [Field L] [Algebra R L]
    (hL : Function.Surjective (algebraMap R L)) {n : ℕ} (B₀ : Module.Basis (Fin n) R B)
    (b : PowerBasis L (L ⊗[R] B)) :
    ∃ (r : R) (x : B), algebraMap R L r ≠ 0 ∧ ((1 : L) ⊗ₜ[R] x) = b.gen ∧
      ∃ c : PowerBasis (Localization.Away r) (Localization.Away r ⊗[R] B),
        c.dim = b.dim ∧ c.gen = (1 : Localization.Away r) ⊗ₜ[R] x := by
  classical
  obtain ⟨x, hx⟩ := TensorProduct.mk_surjective R B L hL b.gen
  change ((1 : L) ⊗ₜ[R] x) = b.gen at hx
  have hn : n = b.dim := by
    have hl := Module.finrank_eq_card_basis (B₀.baseChange L)
    have hr := Module.finrank_eq_card_basis b.basis
    simpa only [Fintype.card_fin] using hl.symm.trans hr
  let e := finCongr hn
  let a := b.basis.reindex e.symm
  let v (i : Fin n) := x ^ i.val
  let d := B₀.det v
  have hv : (fun i => (1 : L) ⊗ₜ[R] v i) = a := by
    funext i
    rw [Module.Basis.reindex_apply, PowerBasis.coe_basis, ← hx]
    change ((1 : L) ⊗ₜ[R] (x ^ i.val)) = ((1 : L) ⊗ₜ[R] x) ^ i.val
    simp
  have hd : IsUnit (algebraMap R L d) := by
    rw [← actualBasisDet_baseChange B₀ v, hv]
    exact (B₀.baseChange L).isUnit_det a
  let S := Localization.Away d
  let w (i : Fin n) := (1 : S) ⊗ₜ[R] v i
  have hDet : IsUnit ((B₀.baseChange S).det w) := by
    rw [actualBasisDet_baseChange B₀ v]
    exact IsLocalization.Away.algebraMap_isUnit d
  obtain ⟨hInd, hSpan⟩ := ((B₀.baseChange S).is_basis_iff_det).mpr hDet
  let c : PowerBasis S (S ⊗[R] B) :=
    { gen := (1 : S) ⊗ₜ[R] x
      dim := n
      basis := Module.Basis.mk hInd hSpan.ge
      basis_eq_pow := fun i => by
        rw [Module.Basis.mk_apply]
        change ((1 : S) ⊗ₜ[R] (x ^ i.val)) = ((1 : S) ⊗ₜ[R] x) ^ i.val
        simp }
  exact ⟨d,x,hd.ne_zero,hx,c,hn,rfl⟩

/-- The original chosen power family has an actual monic algebra
presentation on the same principal open of the original coefficients. -/
theorem actualMonogenicPresentation_exists_on_principalOpen
    {L : Type} [Field L] [Algebra R L] (hL : Function.Surjective (algebraMap R L))
    {n : ℕ} (B₀ : Module.Basis (Fin n) R B) (b : PowerBasis L (L ⊗[R] B)) :
    ∃ (r : R) (x : B), algebraMap R L r ≠ 0 ∧ ((1 : L) ⊗ₜ[R] x) = b.gen ∧
      ∃ (p : (Localization.Away r)[X]) (_ : p.Monic)
        (e : AdjoinRoot p ≃ₐ[Localization.Away r] (Localization.Away r ⊗[R] B)),
          p.natDegree = b.dim ∧ e (AdjoinRoot.root p) =
            (1 : Localization.Away r) ⊗ₜ[R] x := by
  obtain ⟨r,x,hr,hx,c,hc,hGen⟩ := actualPowerBasis_exists_on_principalOpen hL B₀ b
  have hUnits (s : Submonoid.powers r) : IsUnit ((algebraMap R L) s.val) := by
    obtain ⟨j, hj⟩ := s.property
    rw [← hj, map_pow]
    exact (isUnit_iff_ne_zero.mpr hr).pow _
  let g : Localization.Away r →+* L := IsLocalization.lift hUnits
  let : Nontrivial (Localization.Away r) := g.domain_nontrivial
  obtain ⟨e, he⟩ := actualPowerBasisAdjoinRootEquiv c
  exact ⟨r, x, hr, hx, c.minpolyGen, c.minpolyGen_monic, e,
    c.natDegree_minpolyGen.trans hc, he.trans hGen⟩

end WP.AlgebraicGeometry
