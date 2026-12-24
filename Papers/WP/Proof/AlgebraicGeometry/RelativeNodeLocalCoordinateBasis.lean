import Mathlib.RingTheory.Nakayama
import Mathlib.RingTheory.Noetherian.Orzech
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.LinearAlgebra.TensorProduct.Quotient

/-! Lifting a full residue basis to actual local relative coordinates. -/

noncomputable section
set_option autoImplicit false

open IsLocalRing Module TensorProduct

namespace WP.AlgebraicGeometry

/-- Regular ambient functions whose differentials span the closed-fibre differential module lift to an actual local basis, when indexed by the local rank. -/
theorem relativeNodeLocalBasis_of_spans_residue
    {A M ι : Type*} [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
    [AddCommGroup M] [Module A M] [Module.Finite A M]
    (b : Basis ι A M) (v : ι → M)
    (hSpan : Submodule.span (ResidueField A) (Set.range fun i => (1 : ResidueField A) ⊗ₜ[A] v i) = ⊤) :
    ∃ B : Basis ι A M, ∀ i, B i = v i := by
  let κ := ResidueField A
  let m := maximalIdeal A
  let J := m • (⊤ : Submodule A M)
  let e := TensorProduct.quotTensorEquivQuotSMul M m
  have hs : Submodule.span A (Set.range fun i => (1 : A ⧸ m) ⊗ₜ[A] v i) = ⊤ := by
    change Submodule.span A (Set.range fun i => (1 : κ) ⊗ₜ[A] v i) = ⊤
    rw [← Submodule.restrictScalars_span A κ residue_surjective, hSpan]
    rfl
  have hq : Submodule.span A (Set.range fun i => J.mkQ (v i)) = ⊤ := by
    have hs' : (Submodule.span A (Set.range fun i => (1 : A ⧸ m) ⊗ₜ[A] v i)).map e.toLinearMap =
        (⊤ : Submodule A ((A ⧸ m) ⊗[A] M)).map e.toLinearMap := congrArg (Submodule.map e.toLinearMap) hs
    rw [Submodule.map_span, ← Set.range_comp, Submodule.map_top, LinearEquiv.range] at hs'
    have hcomp : ((e.toLinearMap : ((A ⧸ m) ⊗[A] M) → M ⧸ J) ∘ fun i => (1 : A ⧸ m) ⊗ₜ[A] v i) =
        fun i => J.mkQ (v i) := by
      funext i
      exact TensorProduct.quotTensorEquivQuotSMul_mk_one_tmul m (v i)
    rw [hcomp] at hs'
    exact hs'
  let F := b.constr A v
  have hsurj : Function.Surjective (J.mkQ ∘ₗ F) := by
    rw [← LinearMap.range_eq_top, LinearMap.range_comp, b.constr_range, Submodule.map_span,
      ← Set.range_comp]
    exact hq
  have hm : m ≤ (⊥ : Ideal A).jacobson := by rw [jacobson_eq_maximalIdeal _ bot_ne_top]
  have hF : Function.Surjective F := F.surjective_of_surjective_comp_mkQ m hm hsurj
  let E := LinearEquiv.ofBijective F (IsNoetherian.bijective_of_surjective_endomorphism F hF)
  exact ⟨b.map E, fun i => b.constr_basis A v i⟩

end WP.AlgebraicGeometry
