import Papers.WP.Proof.AlgebraicGeometry.ActualBranchTraceSeveralBound
/-! The equality case determines the conductor square over two separate branches. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Module Function

namespace WP.AlgebraicGeometry.MarkedCurves.BranchTrace

variable {K : Type} [Field K]

open PencilTangent

variable {R B C : Type} [CommRing R] [CommRing B] [CommRing C] [Algebra K R]
    [Algebra R B] [Algebra R C] [Algebra K B] [IsScalarTower K R B]
    [Algebra K C] [IsScalarTower K R C] {τ : Type} [Fintype τ]
    (ρ : τ → R →ₐ[K] K) (hρ : Injective ρ) (i : B →ₐ[R] C)
variable [IsDomain R] [Free R B] [Module.Finite R B] [Free R C] [Module.Finite R C]
    (hi : Injective i) {d : R} (hd : d ≠ 0) (hs : ∀ c, d • c ∈ i.toLinearMap.range)
    (ht : Injective (Algebra.traceForm R B))
    [IsAlgClosed K] {σ : τ → Type} [∀ t, Fintype (σ t)] (v : ∀ t, σ t → B →ₐ[K] K)
    (hv : ∀ t, ∀ u : B →ₐ[K] K, (∀ r, u (algebraMap R B r) = ρ t r) → ∃ z, v t z = u)

variable [Module.Finite K (TraceDefect R B)]
include hi hd hs ht hv hρ

theorem paired_of_bound {ν : Type} [Fintype ν]
    (hb : finrank K (TraceDefect R B) + (∑ t, Fintype.card (σ t)) ≤
      Fintype.card ν + Fintype.card τ * finrank R B)
    (w : (ν × Bool) → C →ₐ[K] K) (hw : Injective w)
    (he : ∀ z b, w (z, true) (i b) = w (z, false) (i b)) :
    finrank K (C ⧸ i.toLinearMap.range) = Fintype.card ν ∧
    finrank K (TraceDefect R B) + (∑ t, Fintype.card (σ t)) =
      Fintype.card ν + Fintype.card τ * finrank R B ∧
    ∀ c : C, (∃ b, i b = c) ↔ ∀ z, w (z, true) c = w (z, false) c := by
  obtain ⟨_,h⟩ := several_bound ρ hρ i hi hd hs ht v hv
  let P := i.toLinearMap.range.restrictScalars K
  let l := P.liftQ (jump w) (by
    rintro _ ⟨b,rfl⟩
    rw [LinearMap.mem_ker]
    ext z
    change w (z, true) (i b) - w (z, false) (i b) = 0
    rw [he, sub_self])
  have hl : Surjective l := by
    intro u
    obtain ⟨c,rfl⟩ := jump_onto w hw u
    exact ⟨P.mkQ c,rfl⟩
  have : Module.Finite K (C ⧸ P) := inferInstanceAs (Module.Finite K (C ⧸ i.toLinearMap.range))
  have hd' := l.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hl, finrank_top, finrank_pi] at hd'
  change finrank K (C ⧸ P) + _ ≤ _ at h
  have hz : finrank K l.ker = 0 := by omega
  have hsub := finrank_zero_iff.mp hz
  have hker : l.ker = ⊥ := by
    exact eq_bot_iff.mpr fun x hx =>
      congrArg Subtype.val (Subsingleton.elim (⟨x,hx⟩ : l.ker) 0)
  refine ⟨show finrank K (C ⧸ P) = _ from by omega,by omega,fun c => ⟨?_,?_⟩⟩
  · rintro ⟨b,rfl⟩ z
    exact he z b
  · intro hc
    change c ∈ P
    rw [← Submodule.Quotient.mk_eq_zero]
    apply LinearMap.ker_eq_bot.mp hker
    rw [map_zero]
    ext z
    exact sub_eq_zero.mpr (hc z)

end WP.AlgebraicGeometry.MarkedCurves.BranchTrace
