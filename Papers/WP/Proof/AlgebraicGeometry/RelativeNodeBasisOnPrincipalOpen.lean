import Mathlib.LinearAlgebra.Charpoly.BaseChange
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
import Mathlib.RingTheory.Noetherian.Orzech

/-! A full basis over the actual residue field extends to a principal neighborhood of the point. -/

noncomputable section
set_option autoImplicit false

open Module TensorProduct

namespace WP.AlgebraicGeometry

/-- A tuple spanning the true residue fibre of a finite free module is a basis after localizing away from its transition determinant. -/
theorem relativeNodeBasis_away_of_spans_residue
    {A M ι : Type*} [CommRing A] [AddCommGroup M] [Module A M] [Finite ι]
    (b : Basis ι A M) (v : ι → M) (q : Ideal A) [q.IsPrime]
    (hSpan : Submodule.span q.ResidueField (Set.range fun i => (1 : q.ResidueField) ⊗ₜ[A] v i) = ⊤) :
    ∃ d ∉ q, let T := Localization.Away d
      ∃ B : Basis ι T (T ⊗[A] M), ∀ i, B i = (1 : T) ⊗ₜ[A] v i := by
  let K := q.ResidueField
  let bK := b.baseChange K
  let F := b.constr A v
  let : Module.Finite A M := Module.Finite.of_basis b
  let : Module.Free A M := Module.Free.of_basis b
  let d := LinearMap.det F
  have hk (i : ι) : F.baseChange K (bK i) = (1 : K) ⊗ₜ[A] v i := by
    change F.baseChange K ((b.baseChange K) i) = _
    rw [Basis.baseChange_apply, LinearMap.baseChange_tmul, Basis.constr_basis]
  have hkRange : LinearMap.range (F.baseChange K) = ⊤ := by
    rw [← bK.constr_self K (F.baseChange K), Basis.constr_range]
    simp_rw [hk]
    exact hSpan
  let : Module.Finite K (K ⊗[A] M) := Module.Finite.of_basis bK
  have hkSurj := LinearMap.range_eq_top.mp hkRange
  have hkUnit : IsUnit (F.baseChange K) :=
    (Module.End.isUnit_iff _).mpr (IsNoetherian.bijective_of_surjective_endomorphism _ hkSurj)
  have hkD : IsUnit (algebraMap A K d) := by
    rw [← LinearMap.det_baseChange]
    exact LinearMap.isUnit_det _ hkUnit
  have hnd : d ∉ q := by
    intro hd
    apply hkD.ne_zero
    change d ∈ RingHom.ker (algebraMap A K)
    rwa [Ideal.ker_algebraMap_residueField]
  refine ⟨d, hnd, ?_⟩
  let T := Localization.Away d
  let bT := b.baseChange T
  let : Module.Finite T (T ⊗[A] M) := Module.Finite.of_basis bT
  let : Module.Free T (T ⊗[A] M) := Module.Free.of_basis bT
  let G := F.baseChange T
  have hT : IsUnit (LinearMap.det G) := by
    rw [LinearMap.det_baseChange]
    exact IsLocalization.Away.algebraMap_isUnit (S := T) d
  have hG : Function.Bijective G :=
    (Module.End.isUnit_iff _).mp ((LinearMap.isUnit_iff_isUnit_det G).mpr hT)
  let E := LinearEquiv.ofBijective G hG
  refine ⟨bT.map E, fun i => ?_⟩
  change F.baseChange T ((b.baseChange T) i) = _
  rw [Basis.baseChange_apply, LinearMap.baseChange_tmul, Basis.constr_basis]

end WP.AlgebraicGeometry
