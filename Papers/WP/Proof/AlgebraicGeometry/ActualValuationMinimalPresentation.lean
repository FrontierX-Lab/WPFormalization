import Papers.WP.Proof.AlgebraicGeometry.ActualNodalPencilCechPresentation

/-! A minimal finite presentation over a valuation ring detects a shortest nonzero relation. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves.Clutch.NodalProjection

open IsLocalRing

variable {V M : Type} [CommRing V] [IsDomain V] [ValuationRing V]
    [AddCommGroup M] [Module V M]

private def insert {n : ℕ} (i : Fin (n + 1)) : (Fin n → V) →ₗ[V] (Fin (n + 1) → V) where
  toFun x := Fin.insertNth (α := fun _ => V) i 0 x
  map_add' x y := by
    ext j
    cases j using Fin.succAboveCases i <;> simp
  map_smul' a x := by
    ext j
    cases j using Fin.succAboveCases i <;> simp

theorem minimal [Module.Finite V M] :
    ∃ (n : ℕ) (f : (Fin n → V) →ₗ[V] M), Function.Surjective f ∧
      ∀ x ∈ f.ker, ∀ i, x i ∈ maximalIdeal V := by
  classical
  have h : ∃ n : ℕ, ∃ f : (Fin n → V) →ₗ[V] M, Function.Surjective f :=
    Module.Finite.exists_fin' V M
  obtain ⟨f,hf⟩ := Nat.find_spec h
  refine ⟨_,f,hf,?_⟩
  have aux {n : ℕ} (g : (Fin n → V) →ₗ[V] M) (hg : Function.Surjective g)
      (he : n = Nat.find h) : ∀ x ∈ g.ker, ∀ i, x i ∈ maximalIdeal V := by
    intro x hx i
    by_contra hu
    obtain ⟨a,ha⟩ := notMem_maximalIdeal.mp hu
    cases n with
    | zero => exact Fin.elim0 i
    | succ n =>
      apply Nat.find_min h (show n < Nat.find h by omega)
      refine ⟨g.comp (insert i),?_⟩
      intro m
      obtain ⟨y,rfl⟩ := hg m
      let z := y - (y i * (↑a⁻¹ : V)) • x
      have hz : z i = 0 := by
        change y i - y i * (↑a⁻¹ : V) * x i = 0
        rw [← ha,mul_assoc,Units.inv_mul,mul_one,sub_self]
      have e : insert i (fun t => z (i.succAbove t)) = z := by
        ext j
        change Fin.insertNth (α := fun _ => V) i 0 (fun t => z (i.succAbove t)) j = z j
        cases j using Fin.succAboveCases i <;> simp [hz]
      refine ⟨fun t => z (i.succAbove t),?_⟩
      rw [LinearMap.comp_apply,e]
      unfold z
      rw [map_sub,map_smul,LinearMap.mem_ker.mp hx,smul_zero,sub_zero]
  exact aux f hf rfl

end WP.AlgebraicGeometry.MarkedCurves.Clutch.NodalProjection
