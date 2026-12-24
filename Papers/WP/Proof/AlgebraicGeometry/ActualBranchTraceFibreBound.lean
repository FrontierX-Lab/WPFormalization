import Papers.WP.Proof.AlgebraicGeometry.ActualBranchTraceQuotient
import Papers.WP.Proof.AlgebraicGeometry.ActualBranchTraceRestriction
import Papers.WP.Proof.AlgebraicGeometry.ActualBranchTraceSpecialization
import Papers.WP.Proof.AlgebraicGeometry.ActualBranchTraceCoordinates

/-! A bound on the normalization quotient using trace functionals on a special fibre. -/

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
    [Algebra K C] [IsScalarTower K R C] (ρ : R →ₐ[K] K) (i : B →ₐ[R] C)
variable [IsDomain R] [Free R B] [Module.Finite R B] [Free R C] [Module.Finite R C]
    (hi : Injective i) {d : R} (hd : d ≠ 0) (hs : ∀ c, d • c ∈ i.toLinearMap.range)
    (ht : Injective (Algebra.traceForm R B))
    [IsAlgClosed K] {σ : Type} [Fintype σ] (v : σ → B →ₐ[K] K)
    (hv : ∀ u : B →ₐ[K] K, (∀ r, u (algebraMap R B r) = ρ r) → ∃ z, v z = u)

omit [IsDomain R] [Free R B] [Module.Finite R B] [Fintype σ] in
include hv in
theorem restriction_zero (c : C) (b : B) (hb : ∀ z, v z b = 0) :
    ρ (restriction i c b) = 0 := by
  rw [restriction_apply]
  apply trace_zero
  intro u hu
  obtain ⟨z,hz⟩ := hv (u.comp (i.restrictScalars K)) (fun r => by
    change u (i (algebraMap R B r)) = ρ r
    rw [i.commutes, hu])
  rw [map_mul]
  have he : u (i b) = 0 := (DFunLike.congr_fun hz b).symm.trans (hb z)
  rw [he, mul_zero]

include hi hd hs ht hv in
theorem fibre_bound [Module.Finite K (TraceDefect R B)] :
    Module.Finite K (C ⧸ i.toLinearMap.range) ∧
    finrank K (C ⧸ i.toLinearMap.range) + finrank R B ≤
      finrank K (TraceDefect R B) + Fintype.card σ := by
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
    (coordinates b ρ) (coordinates_onto b ρ)
  have hq := rank_of_vanishing b ρ v j (restriction_zero ρ i v hv)
  rw [Subspace.dual_finrank_eq, finrank_pi, ← finrank_eq_card_basis b] at h
  dsimp only [f] at h
  rw [LinearMap.range_restrictScalars, LinearMap.range_restrictScalars] at h
  exact ⟨h.1,h.2.trans (Nat.add_le_add_left hq _)⟩

end WP.AlgebraicGeometry.MarkedCurves.BranchTrace
