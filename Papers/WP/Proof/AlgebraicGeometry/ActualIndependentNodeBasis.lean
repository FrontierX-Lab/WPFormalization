import Papers.WP.Proof.AlgebraicGeometry.ActualIndependentNodeParameters

/-! Complete the differentials of independent smoothing parameters to a cotangent basis. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Smoothing

open Filter
open scoped _root_.Topology

variable {d : ℕ} {x : Model d} {I : Type} {U : Set (Model d)}

namespace Parameters

variable [Finite I] (P : Parameters d x I U)

theorem independent : LinearIndependent ℂ (fun i => fderiv ℂ (P.f i) x) := by
  classical
  let _ := Fintype.ofFinite I
  rw [Fintype.linearIndependent_iff]
  intro g h i
  have he := DFunLike.congr_fun h (P.direction i)
  rw [sum_apply,Finset.sum_eq_single i] at he
  · exact (mul_eq_zero.mp he).resolve_right (fun z => (P.diagonal i i).mp z rfl)
  · intro j _ hji
    rw [smul_apply,(P.diagonal j i).mpr hji,smul_zero]
  · simp

theorem basis : ∃ (e : I ↪ Fin d) (b : Module.Basis (Fin d) ℂ (Model d →L[ℂ] ℂ)),
    ∀ i, b (e i) = fderiv ℂ (P.f i) x := by
  classical
  let f := fun i => fderiv ℂ (P.f i) x
  have h : LinearIndepOn ℂ id (Set.range f) := P.independent.linearIndepOn_id
  let B := Module.Basis.extend h
  let J := h.extend (Set.subset_univ _)
  let _ : Fintype ↥J := FiniteDimensional.fintypeBasisIndex B
  have hcard : Fintype.card ↥J = d := by
    rw [← Module.finrank_eq_card_basis B,← LinearMap.toContinuousLinearMap.finrank_eq,
      Module.finrank_linearMap]
    simp [Model]
  let a := Fintype.equivFinOfCardEq hcard
  let t : I → ↥J := fun i => ⟨f i,Module.Basis.subset_extend h (Set.mem_range_self _)⟩
  have ht : Function.Injective t := fun _ _ e => P.independent.injective (congrArg Subtype.val e)
  refine ⟨⟨a ∘ t,a.injective.comp ht⟩,B.reindex a,?_⟩
  intro i
  change (B.reindex a) (a (t i)) = _
  rw [Module.Basis.reindex_apply,a.symm_apply_apply]
  exact Module.Basis.extend_apply_self h (t i)

end Parameters

theorem coframe (b : Module.Basis (Fin d) ℂ (Model d →L[ℂ] ℂ)) :
    ∃ E : Model d ≃L[ℂ] Model d, ∀ y i, E y i = b i y := by
  let L : Model d →L[ℂ] Model d := ContinuousLinearMap.pi b
  have hi : Function.Injective L := by
    intro u v he
    let ev := ContinuousLinearMap.apply ℂ (E := Model d) ℂ
    have eq : (ev u).toLinearMap = (ev v).toLinearMap := b.ext fun i => congrFun he i
    funext i
    exact DFunLike.congr_fun eq (ContinuousLinearMap.proj i)
  let E := ContinuousLinearEquiv.ofBijective L (LinearMap.ker_eq_bot.mpr hi)
    (LinearMap.range_eq_top.mpr (LinearMap.injective_iff_surjective.mp hi))
  exact ⟨E,fun _ _ => rfl⟩


end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Smoothing
