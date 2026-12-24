import Papers.WP.Proof.AlgebraicGeometry.ActualPencilGradedFrame
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

/-! One affine chart of a homogeneous pencil frame. Finite relations can all be
read in one sufficiently large degree. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Module

namespace WP.AlgebraicGeometry.MarkedCurves.PencilGrad

variable {ι : Type} {d : ι → ℕ} {o : ι} {K : Type} [Field K]
    {A : Type} [CommRing A] [Algebra K A] {G : ℕ → Submodule K A} {s t : A}

namespace Monomial

def exchange (d : ι → ℕ) (n : ℕ) (r : Monomial d n) : Monomial d n :=
  mk (r.val.1, n - (d r.val.1 + r.val.2)) (by dsimp; have := r.property; omega)

theorem exchange_involutive (d : ι → ℕ) (n : ℕ) : Function.Involutive (exchange d n) := by
  intro r
  apply Monomial.ext
  apply Prod.ext
  · rfl
  · simp only [exchange, val_mk]
    have := r.property
    omega

end Monomial

namespace Frame

variable (B : Frame K G s t d o)

def swap : Frame K G t s d o where
  v := B.v
  unit := B.unit
  degree_zero := B.degree_zero
  zero_unique := B.zero_unique
  degree := B.degree
  mem := B.mem
  basis n := (B.basis n).reindex (Monomial.exchange_involutive d n).toPerm
  apply n r := by
    rw [Basis.reindex_apply]
    change ((B.basis n) (Monomial.exchange d n r)).val = _
    rw [B.apply]
    simp only [Monomial.exchange, Monomial.val_mk]
    have := r.property
    rw [show n - (d r.val.1 + (n - (d r.val.1 + r.val.2))) = r.val.2 by omega,
      mul_right_comm]

include B in
theorem cancel_power (n k : ℕ) (a : G n) (h : a.val * t ^ k = 0) : a = 0 := by
  let f : G n →ₗ[K] A := (LinearMap.mulRight K (t ^ k)).comp (G n).subtype
  let j (r : Monomial d n) : Monomial d (n + k) :=
    Monomial.mk r.val (r.property.trans (Nat.le_add_right _ _))
  have hj : Function.Injective j := fun _ _ e =>
    Monomial.ext (congrArg (fun r : Monomial d (n + k) => r.val) e)
  have he : f ∘ B.basis n = (G (n + k)).subtype ∘ B.basis (n + k) ∘ j := by
    funext r
    change (B.basis n r).val * t ^ k = (B.basis (n + k) (j r)).val
    rw [B.apply, B.apply]
    simp only [j, Monomial.val_mk]
    have := r.property
    rw [mul_assoc, ← pow_add,
      show n - (d r.val.1 + r.val.2) + k = n + k - (d r.val.1 + r.val.2) by omega]
  have hi : LinearIndependent K (f ∘ B.basis n) := by
    rw [he]
    exact ((B.basis (n + k)).linearIndependent.comp j hj).map'
      (G _).subtype (LinearMap.ker_eq_bot.mpr (G _).subtype_injective)
  exact LinearMap.injective_of_linearIndependent (B.basis n).span_eq hi
    (show f a = f 0 from h.trans (map_zero _).symm)

variable {W : Type} [CommRing W] [Algebra K W]

/-- If the degree-n ratios are injective and exhaust the chart, then the
dehomogenizations of the primitive generators form a basis over K[s/t]. -/
theorem affine_readout (read : ∀ n, G n →ₗ[K] W) (z : W) (x : ι → W)
    (hi : ∀ n, Function.Injective (read n)) (he : ∀ y : W, ∃ n, ∃ a, read n a = y)
    (hm : ∀ n r, read n (B.basis n r) = x r.val.1 * z ^ r.val.2) :
    ∃ b : Basis (ι × ℕ) K W, ∀ j n, b (j, n) = x j * z ^ n := by
  let u (r : ι × ℕ) := x r.1 * z ^ r.2
  have hlin : LinearIndependent K u := by
    apply linearIndependent_iff_finset_linearIndependent.mpr
    intro S
    let n := S.sup (fun r => d r.1 + r.2)
    let j (r : S) : Monomial d n :=
      Monomial.mk r.val (Finset.le_sup (f := fun r => d r.1 + r.2) r.property)
    have hj : Function.Injective j := fun _ _ e =>
      Subtype.ext (congrArg (fun r : Monomial d n => r.val) e)
    have h : LinearIndependent K (read n ∘ B.basis n ∘ j) :=
      ((B.basis n).linearIndependent.comp j hj).map' (read n) (LinearMap.ker_eq_bot.mpr (hi n))
    have eq : read n ∘ B.basis n ∘ j = u ∘ Subtype.val := funext fun r => hm n (j r)
    exact eq ▸ h
  have hsp : ⊤ ≤ Submodule.span K (Set.range u) := by
    intro y _
    obtain ⟨n, a, rfl⟩ := he y
    have h : ⊤ ≤ (Submodule.span K (Set.range u)).comap (read n) := by
      rw [← (B.basis n).span_eq]
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨r, rfl⟩
      exact Submodule.subset_span ⟨r.val, (hm n r).symm⟩
    exact h (Submodule.mem_top : a ∈ ⊤)
  exact ⟨Basis.mk hlin hsp, fun _ _ => Basis.mk_apply _ _ _⟩

end Frame

end WP.AlgebraicGeometry.MarkedCurves.PencilGrad
