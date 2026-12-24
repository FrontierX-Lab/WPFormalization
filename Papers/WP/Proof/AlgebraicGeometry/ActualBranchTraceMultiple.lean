import Papers.WP.Proof.AlgebraicGeometry.ActualBranchTracePinch

/-! Simultaneous restriction of trace duals over finitely many ground points. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Module Function

namespace WP.AlgebraicGeometry.MarkedCurves.BranchTrace

variable {K : Type} [Field K]

variable {ι τ R B : Type} [CommRing R] [CommRing B] [Algebra K R] [Algebra R B]
    [Algebra K B] [IsScalarTower K R B] [Fintype ι]
    (b : Basis ι R B) [Fintype τ] (ρ : τ → R →ₐ[K] K)


def sample : Dual R B →ₗ[K] (τ → Dual K (ι → K)) :=
  LinearMap.pi fun t => coordinates b (ρ t)

omit [Fintype τ] in
theorem sample_onto [Finite τ] (hρ : Injective ρ) : Surjective (sample b ρ) := by
  classical
  let _ := Fintype.ofFinite τ
  intro u
  let e := Pi.basisFun K ι
  choose c hc using fun a => interpolate ρ hρ (fun t => u t (e a)) Finset.univ
  refine ⟨b.constr R c,funext fun t => e.ext fun a => ?_⟩
  change ρ t (b.constr R c (e.constr K b (e a))) = _
  rw [Basis.constr_basis, Basis.constr_basis]
  exact hc a t (Finset.mem_univ _)

theorem sample_rank {C : Type} [AddCommGroup C] [Module K C] (j : C →ₗ[K] Dual R B) :
    finrank K ((sample b ρ).comp j).range ≤
      ∑ t, finrank K ((coordinates b (ρ t)).comp j).range := by
  let g := (sample b ρ).comp j
  let p (t) := (coordinates b (ρ t)).comp j
  have h (t) (x : g.range) : x.val t ∈ (p t).range := by
    obtain ⟨c,e⟩ := x.property
    exact ⟨c,congrFun e t⟩
  let a : g.range →ₗ[K] (∀ t, (p t).range) :=
    LinearMap.pi fun t =>
      ((LinearMap.proj t).comp g.range.subtype).codRestrict (p t).range (h t)
  have e : Injective a := fun x y he =>
    Subtype.ext (funext fun t => congrArg Subtype.val (congrFun he t))
  have le := LinearMap.finrank_le_finrank_of_injective e
  rw [finrank_pi_fintype] at le
  exact le

end WP.AlgebraicGeometry.MarkedCurves.BranchTrace
