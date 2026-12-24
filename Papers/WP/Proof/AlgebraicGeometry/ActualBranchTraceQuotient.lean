import Papers.WP.Proof.AlgebraicGeometry.ActualPencilWeightedTraceDimension

/-! A bound on the normalization quotient using trace functionals on a special fibre. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Module Function

namespace WP.AlgebraicGeometry.MarkedCurves.BranchTrace

variable {K : Type} [Field K]

variable {B C M U : Type} [AddCommGroup B] [AddCommGroup C] [AddCommGroup M] [AddCommGroup U]
    [Module K B] [Module K C] [Module K M] [Module K U]

/-- The part of the trace quotient already accounted for by a finite enlargement. -/
theorem defect_bound (i : B →ₗ[K] C) (j : C →ₗ[K] M) (f : B →ₗ[K] M)
    (h : ∀ b, j (i b) = f b) (hj : Injective j)
    [Module.Finite K (M ⧸ f.range)] [Module.Finite K U] (q : M →ₗ[K] U) (hq : Surjective q) :
    Module.Finite K (C ⧸ i.range) ∧
    finrank K (C ⧸ i.range) + finrank K U ≤
      finrank K (M ⧸ f.range) + finrank K (q.comp j).range := by
  let P := (q.comp j).range
  let p := f.range.liftQ (P.mkQ.comp q) (by
    rintro _ ⟨b,rfl⟩
    rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero]
    exact ⟨i b, congrArg q (h b)⟩)
  have hp : Surjective p := by
    intro x
    obtain ⟨u,rfl⟩ := P.mkQ_surjective x
    obtain ⟨m,rfl⟩ := hq u
    exact ⟨f.range.mkQ m, rfl⟩
  let l := i.range.liftQ (f.range.mkQ.comp j) (by
    rintro _ ⟨b,rfl⟩
    rw [LinearMap.mem_ker, LinearMap.comp_apply, h, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero]
    exact ⟨b,rfl⟩)
  have hl : Injective l := by
    apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    obtain ⟨c,rfl⟩ := i.range.mkQ_surjective x
    change f.range.mkQ (j c) = 0 at hx
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hx ⊢
    obtain ⟨b,hb⟩ := hx
    exact ⟨b,hj ((h b).trans hb)⟩
  have hker (x) : l x ∈ p.ker := by
    obtain ⟨c,rfl⟩ := i.range.mkQ_surjective x
    rw [LinearMap.mem_ker]
    change P.mkQ (q (j c)) = 0
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact ⟨c,rfl⟩
  have hle := LinearMap.finrank_le_finrank_of_injective
    (show Injective (l.codRestrict p.ker hker) from fun _ _ e => hl (congrArg Subtype.val e))
  have hr := p.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hp, finrank_top] at hr
  have hs := Submodule.finrank_quotient_add_finrank P
  refine ⟨Module.Finite.of_injective l hl, ?_⟩
  change _ ≤ _ + finrank K P
  omega

end WP.AlgebraicGeometry.MarkedCurves.BranchTrace
