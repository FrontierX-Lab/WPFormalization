import Papers.WP.Proof.AlgebraicGeometry.ActualIntegralCoverRadical

/-! All residue fields of the valuation base are algebraically closed. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Prestable WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry.MarkedCurves.IntegralCover

open Polynomial

variable {R : Type} [CommRing R] [IsDomain R] (K : Type) [Field K] [Algebra R K]
    [IsFractionRing R K] [IsAlgClosed K]

omit [IsDomain R] in
include K in
theorem closed_image [IsIntegrallyClosed R] {L : Type} [Field L] (f : R →+* L)
    (hf : Function.Surjective f) : IsAlgClosed L := by
  apply IsAlgClosed.of_exists_root
  intro p hp hi
  obtain ⟨q, hq, _, hm⟩ := lifts_and_natDegree_eq_and_monic
    ((mem_lifts p).mpr (Polynomial.map_surjective f hf p)) hp
  have hd : q.degree ≠ 0 := by
    rw [← hm.degree_map f, hq]
    exact (degree_pos_of_irreducible hi).ne'
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_aeval_eq_zero_of_injective K
    (IsFractionRing.injective R K) q hd
  obtain ⟨a, rfl⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral
    (show _root_.IsIntegral R x from ⟨q, hm, hx⟩)
  have ha : q.eval a = 0 := by
    apply IsFractionRing.injective R K
    rw [map_zero, ← eval₂_at_apply]
    exact hx
  exact ⟨f a, by rw [← hq, eval_map, eval₂_at_apply, ha, map_zero]⟩

include K in
theorem closed_residue [ValuationRing R] (p : Ideal R) [p.IsPrime] :
    IsAlgClosed p.ResidueField := by
  let S := Localization.AtPrime p
  have hm : p.primeCompl ≤ nonZeroDivisors R := p.primeCompl_le_nonZeroDivisors
  let g : S →+* K := IsLocalization.lift (M := p.primeCompl) (g := algebraMap R K)
    (fun y => IsLocalization.map_units K (⟨y.val, hm y.property⟩ : nonZeroDivisors R))
  let : Algebra S K := g.toAlgebra
  have : IsScalarTower R S K := IsScalarTower.of_algebraMap_eq fun x =>
    (IsLocalization.lift_eq (M := p.primeCompl) _ x).symm
  have : IsFractionRing S K :=
    IsFractionRing.isFractionRing_of_isLocalization p.primeCompl S K hm
  have : IsIntegrallyClosed S := isIntegrallyClosed_of_isLocalization S p.primeCompl hm
  exact closed_image K (IsLocalRing.residue S) IsLocalRing.residue_surjective

end WP.AlgebraicGeometry.MarkedCurves.IntegralCover
