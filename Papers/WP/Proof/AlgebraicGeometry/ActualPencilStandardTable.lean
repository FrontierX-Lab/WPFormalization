import Papers.WP.Proof.AlgebraicGeometry.ActualPencilUniformTable

/-! Reading the two-chart table of the standard relative Proj over any
parameter recovers the original parameter, including its nilpotents. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.AlgebraicGeometry.MarkedCurves.PencilGrad

open Table MvPolynomial

variable {m r : ℕ} {R : Type} [CommRing R] [Algebra ℂ R]
    (a : Coord (weight m r) none →ₐ[ℂ] R)

attribute [local instance] standardGrading
local notation "π" => Carrier.coordinates (universal_good (weight m r) none)
  (MvPolynomial.map a.toRingHom)
local notation "deg" => weight m r

theorem primitive_product (i j k : Primitive m r) :
    π (primitive a i * primitive a j) k =
      entry (d := deg) (a ∘ universal deg none) i j k := by
  rw [Carrier.coord_mul, mult]
  simp only [primitive, LinearEquiv.apply_symm_apply, ite_mul, mul_ite, one_mul, mul_one,
    zero_mul, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  exact entry_map a.toRingHom (universal deg none) _ _ _

theorem standard_product (i j : Primitive m r) :
    ∑ z : Monomial deg (deg i + deg j), a (universal deg none ⟨(i, j), z⟩) •
      (pieceBasis a (deg i + deg j) z).val = primitive a i * primitive a j := by
  apply (π).injective
  funext k
  rw [map_sum, Finset.sum_apply, primitive_product, entry]
  apply Finset.sum_congr rfl
  intro z _
  have h : Transport.fullBasis a ⟨deg i + deg j, z⟩ = (pieceBasis a _ z).val :=
    congrFun (DirectSum.IsInternal.collectedBasis_coe
      (DirectSum.Decomposition.isInternal _) (pieceBasis a)) ⟨deg i + deg j, z⟩
  rw [coord_smul, ← h, Transport.fullBasis_apply, homogeneousTerm,
    LinearEquiv.apply_symm_apply]
  simp [eq_comm, mul_assoc]

theorem standard_table :
    (standardAffineFrame a).table = a ∘ universal deg none :=
  (standardUniform a).onProj_table (variableAt_mem a false) (variableAt_mem a true) _
    (standard_product a)

theorem standard_point : (standardAffineFrame a).point rfl = a := by
  apply Table.unique
  intro p
  rw [PencilLift.AffineFrame.point_apply, standard_table]
  rfl

end WP.AlgebraicGeometry.MarkedCurves.PencilGrad
