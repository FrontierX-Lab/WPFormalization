import Papers.WP.Proof.AlgebraicGeometry.ActualComplexFibreVerticalShuffle

/-! A four-form whose vertical contraction vanishes drops out of every horizontal
test. The alternating-map argument works for all base dimensions at once. -/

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

variable {q n : ℕ} {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup H] [NormedSpace ℝ H] {x y : E}

theorem vanishes_of_vertical (b : E [⋀^Fin 4]→ₗ[ℝ] ℝ)
    (h : ∀ u v, b ![u, v, x, y] = 0) (v : Fin 4 → E)
    (hx : x ∈ Set.range v) (hy : y ∈ Set.range v) (hne : x ≠ y) : b v = 0 := by
  obtain ⟨i, hi⟩ := hx
  obtain ⟨j, hj⟩ := hy
  let u := v ∘ Equiv.swap 2 i
  let k := (Equiv.swap 2 i).symm j
  have hu : u 2 = x := by simp [u, hi]
  have hk : u k = y := by simp [u, k, hj]
  have h₂ : 2 ≠ k := fun he => hne (hu.symm.trans ((congrArg u he).trans hk))
  let w := u ∘ Equiv.swap 3 k
  have he : w = ![w 0, w 1, x, y] := by
    funext l
    fin_cases l
    · rfl
    · rfl
    · change u (Equiv.swap 3 k 2) = x
      rw [Equiv.swap_apply_of_ne_of_ne (by decide) h₂, hu]
    · change u (Equiv.swap 3 k 3) = y
      rw [Equiv.swap_apply_left, hk]
  have hw : b w = 0 := (congrArg b he).trans (h _ _)
  have ht : b u = 0 := by
    rw [b.map_congr_perm u (Equiv.swap 3 k), show b (u ∘ Equiv.swap 3 k) = 0 from hw,
      smul_zero]
  rw [b.map_congr_perm v (Equiv.swap 2 i), show b (v ∘ Equiv.swap 2 i) = 0 from ht, smul_zero]

theorem vanish_tensor (L : E →L[ℝ] H) (b : E [⋀^Fin 4]→ₗ[ℝ] ℝ)
    (a : H [⋀^Fin q]→ₗ[ℝ] ℝ) (v : Fin 4 ⊕ Fin q → E)
    (hx : x ∈ Set.range v) (hy : y ∈ Set.range v) (hne : x ≠ y)
    (hl : L x = 0) (hr : L y = 0) (hb : ∀ u w, b ![u, w, x, y] = 0) :
    (b.domCoprod (a.compLinearMap L.toLinearMap)) v = 0 := by
  let c := a.compLinearMap L.toLinearMap
  change (⇑(∑ σ : Perm.ModSumCongr (Fin 4) (Fin q),
    AlternatingMap.domCoprod.summand b c σ)) v = _
  rw [_root_.sum_apply]
  refine Finset.sum_eq_zero fun σ _ => ?_
  refine Quotient.inductionOn' σ ?_
  intro τ
  rw [AlternatingMap.domCoprod.summand_mk'', _root_.smul_apply,
    MultilinearMap.domDomCongr_apply, MultilinearMap.domCoprod_apply]
  let left := fun i => v (τ (.inl i))
  let right := fun i => L (v (τ (.inr i)))
  change _ • (b left ⊗ₜ[ℝ] a right) = 0
  by_cases ha : a right = 0
  · rw [ha, TensorProduct.tmul_zero, smul_zero]
  have hm (z : E) (hz : z ∈ Set.range v) (h : L z = 0) : z ∈ Set.range left := by
    obtain ⟨k,hk⟩ := hz
    obtain ⟨l, rfl⟩ := τ.surjective k
    cases l with
    | inl i => exact ⟨i, hk⟩
    | inr i => exact (ha (a.map_coord_zero i ((congrArg L hk).trans h))).elim
  rw [vanishes_of_vertical b hb left (hm x hx hl) (hm y hy hr) hne,
    TensorProduct.zero_tmul, smul_zero]

end FibrePatch

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Collision
