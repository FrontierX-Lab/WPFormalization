import Papers.WP.Proof.AlgebraicGeometry.ActualBranchTraceSquare

/-! Dimensions of cokernels of the two local parameters of a split node. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Module Function

namespace WP.AlgebraicGeometry.MarkedCurves.BranchTrace

variable {K R B : Type} [Field K] [CommRing R] [Algebra K R]
    [AddCommGroup B] [Module R B] [Module K B] [IsScalarTower K R B]
    (ρ : R →ₐ[K] K) {t : R} (hk : ∀ r, ρ r = 0 ↔ ∃ y, t * y = r)

def parameter (K B : Type) [Field K] [Algebra K R] [AddCommGroup B] [Module K B]
    [Module R B] [IsScalarTower K R B] (r : R) : B →ₗ[K] B :=
  (r • (LinearMap.id : B →ₗ[R] B)).restrictScalars K


include hk in
theorem parameter_dimension [Nontrivial R] [Module.Finite R B] [Free R B] :
    Module.Finite K (B ⧸ (parameter K B t).range) ∧
    finrank K (B ⧸ (parameter K B t).range) = finrank R B := by
  classical
  let b := Module.Free.chooseBasis R B
  let e := b.equivFun
  let f := LinearMap.pi fun j => ρ.toLinearMap.comp
    ((LinearMap.proj j).comp (e.toLinearMap.restrictScalars K))
  have hf : Surjective f := by
    intro z
    refine ⟨e.symm fun i => algebraMap K R (z i),funext fun j => ?_⟩
    change ρ (e (e.symm _) j) = z j
    rw [LinearEquiv.apply_symm_apply, ρ.commutes]
    rfl
  have he : (parameter K B t).range = f.ker := by
    ext x
    rw [LinearMap.mem_ker]
    constructor
    · rintro ⟨y,rfl⟩
      ext j
      change ρ (e (t • y) j) = 0
      rw [hk,e.map_smul]
      exact ⟨e y j,rfl⟩
    · intro hx
      choose y hy using fun j => (hk (e x j)).mp (congrFun hx j)
      refine ⟨e.symm y,e.injective ?_⟩
      change e (t • e.symm y) = _
      rw [map_smul, LinearEquiv.apply_symm_apply]
      exact funext hy
  rw [he]
  let l := LinearMap.quotKerEquivOfSurjective f hf
  refine ⟨Module.Finite.equiv l.symm, ?_⟩
  rw [l.finrank_eq, finrank_pi, finrank_eq_card_basis b]

end WP.AlgebraicGeometry.MarkedCurves.BranchTrace
