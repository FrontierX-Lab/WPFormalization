import Mathlib.LinearAlgebra.Dual.Lemmas
import Papers.WP.Proof.AlgebraicGeometry.ActualPencilWeightedTraceDimension

/-! A bound on the normalization quotient using trace functionals on a special fibre. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Module Function

namespace WP.AlgebraicGeometry.MarkedCurves.BranchTrace

variable {K : Type} [Field K]

variable {ι σ R B : Type} [CommRing R] [CommRing B] [Algebra K R] [Algebra R B]
    [Algebra K B] [IsScalarTower K R B] [Fintype ι]
    (b : Basis ι R B) (ρ : R →ₐ[K] K)

def liftVector : (ι → K) →ₗ[K] B :=
  (Pi.basisFun K ι).constr K b

def coordinates : Dual R B →ₗ[K] Dual K (ι → K) where
  toFun f := ρ.toLinearMap.comp ((f.restrictScalars K).comp (liftVector b))
  map_add' f g := by ext x; exact map_add ρ _ _
  map_smul' t f := by ext x; exact map_smul ρ _ _

theorem coordinates_onto : Surjective (coordinates b ρ) := by
  intro u
  let e := Pi.basisFun K ι
  let f := b.constr R (fun k => algebraMap K R (u (e k)))
  refine ⟨f,e.ext fun k => ?_⟩
  change ρ (f (e.constr K b (e k))) = _
  rw [Basis.constr_basis]
  change ρ ((b.constr R _) (b k)) = _
  rw [Basis.constr_basis, AlgHom.commutes, Algebra.algebraMap_self_apply]

variable [Fintype σ] (v : σ → B →ₐ[K] K)

def evaluation : (ι → K) →ₗ[K] (σ → K) :=
  LinearMap.pi fun z => (v z).toLinearMap.comp (liftVector b)

theorem rank_of_vanishing {C : Type} [AddCommGroup C] [Module K C]
    (j : C →ₗ[K] Dual R B)
    (h : ∀ c x, (∀ z, v z x = 0) → ρ (j c x) = 0) :
    finrank K ((coordinates b ρ).comp j).range ≤ Fintype.card σ := by
  let E := evaluation b v
  have he : ((coordinates b ρ).comp j).range ≤ E.ker.dualAnnihilator := by
    rintro _ ⟨c,rfl⟩
    rw [Submodule.mem_dualAnnihilator]
    intro u hu
    exact h c (liftVector b u) (fun z => congrFun (LinearMap.mem_ker.mp hu) z)
  have hq := Submodule.finrank_mono he
  have hs := Subspace.finrank_add_finrank_dualAnnihilator_eq E.ker
  have hd := E.finrank_range_add_finrank_ker
  have ht := E.range.finrank_le
  rw [finrank_pi] at ht
  omega

end WP.AlgebraicGeometry.MarkedCurves.BranchTrace
