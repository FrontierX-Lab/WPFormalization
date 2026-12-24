import Papers.WP.Proof.AlgebraicGeometry.ActualPencilWeightedTrace

/-! Finite-dimensional polynomial intervals and their quotients. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Polynomial Module

namespace WP.AlgebraicGeometry.MarkedCurves.PencilTangent

variable {K ι : Type} [Field K]

variable {V W : Type} [AddCommGroup V] [AddCommGroup W] [Module K V] [Module K W]

def interval (e : V ≃ₗ[K] ι → K[X]) (a b : ι → ℕ) : Submodule K V where
  carrier := {v | ∀ i, Bound (a i) (b i) (e v i)}
  zero_mem' := by
    intro i
    rw [map_zero]
    exact Bound.zero _ _
  add_mem' := by
    intro x y hx hy i
    rw [map_add, Pi.add_apply]
    exact (hx i).add (hy i)
  smul_mem' := by
    intro r x hx i
    rw [map_smul, Pi.smul_apply]
    exact (hx i).smul r

def intervalEquiv (e : V ≃ₗ[K] ι → K[X]) (a b : ι → ℕ) :
    interval e a b ≃ₗ[K] ∀ i, Fin (a i + 1 - b i) → K :=
  let g : interval e a b ≃ₗ[K] ∀ i, degreeLT K (a i + 1 - b i) :=
    { toFun := fun x i => ⟨e x.val i, Bound.mem_iff.mp (x.property i)⟩
      invFun := fun x => ⟨e.symm (fun i => (x i).val), fun i => by
        rw [LinearEquiv.apply_symm_apply]
        exact Bound.mem_iff.mpr (x i).property⟩
      left_inv := fun x => Subtype.ext (e.symm_apply_apply x.val)
      right_inv := fun x => funext fun i => Subtype.ext
        (congrFun (e.apply_symm_apply (fun j => (x j).val)) i)
      map_add' := fun x y => funext fun i => Subtype.ext (congrFun (map_add e x.val y.val) i)
      map_smul' := fun r x => funext fun i => Subtype.ext (congrFun (map_smul e r x.val) i) }
  g.trans (LinearEquiv.piCongrRight fun i => degreeLTEquiv K _)

instance interval_finite [Finite ι] (e : V ≃ₗ[K] ι → K[X]) (a b : ι → ℕ) :
    Module.Finite K (interval e a b) :=
  Module.Finite.equiv (intervalEquiv e a b).symm

theorem interval_dim [Fintype ι] (e : V ≃ₗ[K] ι → K[X]) (a b : ι → ℕ) :
    finrank K (interval e a b) = ∑ i, (a i + 1 - b i) := by
  rw [(intervalEquiv e a b).finrank_eq, Module.finrank_pi_fintype]
  exact Finset.sum_congr rfl fun _ _ => (Module.finrank_pi _).trans (Fintype.card_fin _)

/-- Restricting a presentation to finite subspaces computes exactly the same cokernel
when membership reflects through the map and every class meets the finite subspace. -/
theorem interval_quotient (f : V →ₗ[K] W) (P : Submodule K V) (Q : Submodule K W)
    [Module.Finite K Q] (hf : Function.Injective f)
    (h : ∀ x, f x ∈ Q ↔ x ∈ P) (hs : ∀ y, ∃ x, y - f x ∈ Q) :
    finrank K (W ⧸ f.range) + finrank K P = finrank K Q := by
  let u : P →ₗ[K] Q := (f.comp P.subtype).codRestrict Q (fun x => (h _).mpr x.property)
  let v := f.range.mkQ.comp Q.subtype
  have hu : Function.Injective u := fun _ _ e => Subtype.ext (hf (congrArg Subtype.val e))
  have hv : Function.Surjective v := by
    intro x
    obtain ⟨y, rfl⟩ := f.range.mkQ_surjective x
    obtain ⟨z, hz⟩ := hs y
    refine ⟨⟨_, hz⟩, ?_⟩
    change f.range.mkQ (y - f z) = _
    rw [map_sub, show f.range.mkQ (f z) = 0 by
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact ⟨z, rfl⟩,
      sub_zero]
  have he : v.ker = u.range := by
    ext y
    change f.range.mkQ y.val = 0 ↔ _
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    constructor
    · rintro ⟨x, hx⟩
      exact ⟨⟨x, (h x).mp (hx.symm ▸ y.property)⟩, Subtype.ext hx⟩
    rintro ⟨x, rfl⟩
    exact ⟨x.val, rfl⟩
  rw [← (LinearMap.quotKerEquivOfSurjective v hv).finrank_eq, he,
    ← LinearMap.finrank_range_of_inj hu, Submodule.finrank_quotient_add_finrank]

end WP.AlgebraicGeometry.MarkedCurves.PencilTangent
