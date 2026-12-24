import Papers.WP.Proof.Geometry.ActualParabolicCuspClasses

/-! An actual group identification that preserves parabolics also identifies
the original unoriented primitive cusp classes. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open scoped UpperHalfPlane MatrixGroups

namespace WP.Geometry.HyperbolicCusps

variable {Γ Δ : Subgroup SL(2, ℝ)}
variable (E : Γ ≃* Δ)
variable (hTrace : ∀ p : Γ, p ≠ 1 →
  (|Matrix.trace (p : SL(2, ℝ)).val| = 2 ↔ |Matrix.trace (E p : SL(2, ℝ)).val| = 2))

include hTrace in
/-- Primitivity, nonidentity, and the parabolic trace condition transport
along the original group identification. -/
theorem primitiveParabolic_mem_iff_of_equiv (p : Γ) :
    p ∈ primitiveParabolics Γ ↔ E p ∈ primitiveParabolics Δ := by
  constructor
  · rintro ⟨hp,hPar,hPow⟩
    refine ⟨fun h => hp (E.injective (h.trans E.map_one.symm)),(hTrace p hp).mp hPar,?_⟩
    intro q n hn he
    obtain ⟨q,rfl⟩ := E.surjective q
    exact hPow q n hn (E.injective ((map_pow E q n).trans he))
  · rintro ⟨hp,hPar,hPow⟩
    have hp' : p ≠ 1 := fun h => hp (h ▸ E.map_one)
    refine ⟨hp',(hTrace p hp').mpr hPar,?_⟩
    intro q n hn he
    exact hPow (E q) n hn ((map_pow E q n).symm.trans (congrArg E he))

variable [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]

/-- The conjugacy-and-inverse equivalence on the actual primitive cusp
representatives is carried by the same group identification. -/
def parabolicCuspClassesEquiv_of_groupEquiv : ParabolicCuspClass Γ ≃ ParabolicCuspClass Δ := by
  let e := E.toEquiv.subtypeEquiv (primitiveParabolic_mem_iff_of_equiv E hTrace)
  have heVal (q : primitiveParabolics Γ) : (e q).val = E q.val := rfl
  apply Quotient.congr e
  intro p q
  rw [← Quotient.eq,← Quotient.eq,parabolicCuspClass_eq_iff,parabolicCuspClass_eq_iff]
  constructor
  · rintro ⟨b,h | h⟩
    · exact ⟨E b,Or.inl (by simpa only [heVal,map_mul,map_inv] using congrArg E h)⟩
    · exact ⟨E b,Or.inr (by simpa only [heVal,map_mul,map_inv] using congrArg E h)⟩
  · rintro ⟨b,h | h⟩
    · obtain ⟨b,rfl⟩ := E.surjective b
      refine ⟨b,Or.inl (E.injective ?_)⟩
      simpa only [heVal,map_mul,map_inv] using h
    · obtain ⟨b,rfl⟩ := E.surjective b
      refine ⟨b,Or.inr (E.injective ?_)⟩
      simpa only [heVal,map_mul,map_inv] using h

end WP.Geometry.HyperbolicCusps
