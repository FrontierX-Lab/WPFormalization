import Papers.WP.Proof.AlgebraicGeometry.ActualBranchTraceResidueDetection
import Papers.WP.Proof.AlgebraicGeometry.ActualBranchTraceNodeLimit

/-! Dimensions of cokernels of the two local parameters of a split node. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Module Function

namespace WP.AlgebraicGeometry.MarkedCurves.BranchTrace

open PencilTangent

variable {K R B : Type} [Field K] [CommRing R] [CommRing B] [Algebra K R] [Algebra R B]
    [Algebra K B] [IsScalarTower K R B] [CharZero K] [Nontrivial R] [Module.Finite R B] [Free R B]
    (ρ : R →ₐ[K] K) {t : R} (hk : ∀ r, ρ r = 0 ↔ ∃ y, t * y = r)

variable {σ : Type} [Fintype σ] (v : σ → B →ₐ[K] K) (hv : Injective v)
    (he : ∀ z r, v z (algebraMap R B r) = ρ r)

include hk he hv in
theorem smooth_bound (h : ∀ f : Dual R B, ∃ x, ∀ y, Algebra.trace R B (x * y) = t * f y) :
    Module.Finite K (TraceDefect R B) ∧
    finrank K (TraceDefect R B) + Fintype.card σ ≤ finrank R B := by
  let T := parameter K (Dual R B) t
  let P := (Algebra.traceForm R B).range.restrictScalars K
  have hP : T.range ≤ P := by
    rintro _ ⟨f,rfl⟩
    obtain ⟨x,hx⟩ := h f
    exact ⟨x,LinearMap.ext hx⟩
  let p := Submodule.factor hP
  have hp : Surjective p := Submodule.factor_surjective hP
  let E := LinearMap.pi fun z => (v z).toLinearMap
  have hE : Surjective E := by
    intro f
    obtain ⟨c,hc⟩ := interpolate v hv f Finset.univ
    exact ⟨c,funext fun z => hc z (Finset.mem_univ _)⟩
  obtain ⟨l,hl⟩ := E.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hE)
  let a := T.range.mkQ.comp (((Algebra.traceForm R B).restrictScalars K).comp l)
  have ha (x) : a x ∈ p.ker := by
    rw [LinearMap.mem_ker]
    change P.mkQ (Algebra.traceForm R B (l x)) = 0
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact ⟨l x,rfl⟩
  have hi : Injective a := by
    apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    change T.range.mkQ (Algebra.traceForm R B (l x)) = 0 at hx
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hx
    obtain ⟨f,hf⟩ := hx
    have hh (c) : ρ (Algebra.trace R B (l x * c)) = 0 := by
      apply (hk _).mpr
      exact ⟨f c, DFunLike.congr_fun hf c⟩
    have hx' : E (l x) = x := DFunLike.congr_fun hl x
    rw [← hx']
    exact funext fun z => eval_zero_of_trace ρ (l x) hh (v z) (he z)
  obtain ⟨_,hd⟩ := parameter_dimension (B := Dual R B) ρ hk
  have hle := LinearMap.finrank_le_finrank_of_injective
    (show Injective (a.codRestrict p.ker ha) from fun _ _ e => hi (congrArg Subtype.val e))
  rw [finrank_pi] at hle
  have hr := p.finrank_range_add_finrank_ker
  change finrank K (Dual R B ⧸ T.range) = _ at hd
  rw [LinearMap.range_eq_top.mpr hp, finrank_top, hd,
    ← (Module.Free.chooseBasis R B).toDualEquiv.finrank_eq] at hr
  exact ⟨Module.Finite.of_surjective _ hp,(Nat.add_le_add_left hle _).trans_eq hr⟩

end WP.AlgebraicGeometry.MarkedCurves.BranchTrace
