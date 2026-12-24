import Papers.WP.Proof.AlgebraicGeometry.ActualComplexFibreJacobianWedge

/-! In a horizontal top form wedged against a vertical form exactly one shuffle contributes. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MeasureTheory Filter WP.Geometry.Cohomology
open scoped ENNReal NNReal Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Collision
open WP.External.TopPairing Pieces

namespace FibrePatch

open scoped TensorProduct
open Equiv

variable {p q : ℕ} {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup H] [NormedSpace ℝ H]

theorem vertical_tensor (L : E →L[ℝ] H)
    (a : H [⋀^Fin p]→ₗ[ℝ] ℝ) (b : E [⋀^Fin q]→ₗ[ℝ] ℝ)
    (v : Fin p ⊕ Fin q → E) (hv : ∀ j, L (v (.inr j)) = 0) :
    ((a.compLinearMap L.toLinearMap).domCoprod b) v =
      a (fun i => L (v (.inl i))) ⊗ₜ[ℝ] b (fun j => v (.inr j)) := by
  classical
  let c := a.compLinearMap L.toLinearMap
  let t := (1 : Equiv.Perm (Fin p ⊕ Fin q))
  change (⇑(∑ σ : Perm.ModSumCongr (Fin p) (Fin q),
    AlternatingMap.domCoprod.summand c b σ)) v = _
  rw [_root_.sum_apply]
  refine Eq.trans (Finset.sum_eq_single (s := Finset.univ)
    (f := fun i => AlternatingMap.domCoprod.summand c b i v)
    (Quotient.mk'' t : Perm.ModSumCongr (Fin p) (Fin q)) ?_ ?_) ?_
  · intro σ _
    refine Quotient.inductionOn' σ ?_
    intro τ hn
    rw [AlternatingMap.domCoprod.summand_mk'', _root_.smul_apply,
      MultilinearMap.domDomCongr_apply, MultilinearMap.domCoprod_apply]
    have h : ∃ i j, τ (Sum.inl i) = Sum.inr j := by
      by_contra he
      apply hn
      apply Eq.symm
      apply QuotientGroup.eq.mpr
      rw [show t = 1 from rfl, inv_one, one_mul]
      apply Equiv.Perm.mem_sumCongrHom_range_of_perm_mapsTo_inl
      rintro _ ⟨i,rfl⟩
      cases hτ : τ (Sum.inl i) with
      | inl k => exact ⟨k,rfl⟩
      | inr j => exact (he ⟨i,j,hτ⟩).elim
    obtain ⟨i,j,he⟩ := h
    have hz : a (fun k => L (v (τ (.inl k)))) = 0 :=
      a.map_coord_zero i (by rw [he]; exact hv j)
    change _ • (a (fun k => L (v (τ (.inl k)))) ⊗ₜ[ℝ] b (fun k => v (τ (.inr k)))) = 0
    rw [hz, TensorProduct.zero_tmul, smul_zero]
  · simp
  · rw [AlternatingMap.domCoprod.summand_mk'']
    simp only [t, _root_.map_one, one_smul, MultilinearMap.domDomCongr_apply,
      MultilinearMap.domCoprod_apply]
    rfl

theorem vertical_wedge (L : E →L[ℝ] H)
    (a : H [⋀^Fin p]→L[ℝ] ℝ) (b : E [⋀^Fin q]→L[ℝ] ℝ)
    (v : Fin (p + q) → E) (hv : ∀ j, L (v (finSumFinEquiv (.inr j))) = 0) :
    actualRealContinuousWedge p q (a.compContinuousLinearMap L) b v =
      a (fun i => L (v (finSumFinEquiv (.inl i)))) *
        b (fun j => v (finSumFinEquiv (.inr j))) := by
  change LinearMap.mul' ℝ ℝ
    (((a.toAlternatingMap.compLinearMap L.toLinearMap).domCoprod b.toAlternatingMap)
      (v ∘ finSumFinEquiv)) = _
  rw [vertical_tensor L _ _ _ hv]
  rfl

end FibrePatch

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Collision
