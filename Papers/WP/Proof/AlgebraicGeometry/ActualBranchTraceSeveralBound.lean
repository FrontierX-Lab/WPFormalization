import Papers.WP.Proof.AlgebraicGeometry.ActualBranchTraceMultiple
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

theorem several_bound :
    Module.Finite K (C ⧸ i.toLinearMap.range) ∧
    finrank K (C ⧸ i.toLinearMap.range) + Fintype.card τ * finrank R B ≤
      finrank K (TraceDefect R B) + ∑ t, Fintype.card (σ t) := by
  classical
  let b := Module.Free.chooseBasis R B
  let j := (restriction i).restrictScalars K
  let f := (Algebra.traceForm R B).restrictScalars K
  have hf : Module.Finite K (Dual R B ⧸ f.range) := by
    dsimp only [f]
    rw [LinearMap.range_restrictScalars]
    exact inferInstanceAs (Module.Finite K (TraceDefect R B))
  have h := defect_bound (i.toLinearMap.restrictScalars K) j f
    (restriction_comp i hi hd hs) (restriction_injective i hi hd hs ht)
    (sample b ρ) (sample_onto b ρ hρ)
  have hq := (sample_rank b ρ j).trans <| Finset.sum_le_sum fun t _ =>
    rank_of_vanishing b (ρ t) (v t) j (restriction_zero (ρ t) i (v t) (hv t))
  have he : finrank K (τ → Dual K (Module.Free.ChooseBasisIndex R B → K)) =
      Fintype.card τ * finrank R B := by
    rw [finrank_pi_fintype, Finset.sum_const, Finset.card_univ, smul_eq_mul,
      Subspace.dual_finrank_eq, finrank_pi, ← finrank_eq_card_basis b]
  rw [he] at h
  dsimp only [f] at h
  rw [LinearMap.range_restrictScalars, LinearMap.range_restrictScalars] at h
  exact ⟨h.1,h.2.trans (Nat.add_le_add_left hq _)⟩

end WP.AlgebraicGeometry.MarkedCurves.BranchTrace
