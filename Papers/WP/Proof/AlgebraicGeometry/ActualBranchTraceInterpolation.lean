import Papers.WP.Proof.AlgebraicGeometry.ActualBranchTraceFibreBound

/-! Separation of residue values at the two branches over a point. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Module Function

namespace WP.AlgebraicGeometry.MarkedCurves.BranchTrace

variable {K C σ : Type} [Field K] [CommRing C] [Algebra K C]

theorem interpolate (v : σ → C →ₐ[K] K) (hv : Injective v) (z : σ → K)
    (s : Finset σ) : ∃ c : C, ∀ j ∈ s, v j c = z j := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0,by simp⟩
  | @insert i s hi ih =>
    obtain ⟨c,hc⟩ := ih
    have sep (j) (hj : j ∈ s) : ∃ d, v j d = 0 ∧ v i d ≠ 0 := by
      have hne : v i ≠ v j := hv.ne (fun he => hi (he.symm ▸ hj))
      obtain ⟨x,hx⟩ : ∃ x, v i x ≠ v j x := by
        by_contra! h
        exact hne (DFunLike.ext _ _ h)
      refine ⟨x - algebraMap K C (v j x), ?_, ?_⟩
      · simp
      · simpa using sub_ne_zero.mpr hx
    choose d hd he using sep
    let t := ∏ j ∈ s.attach, d j.1 j.2
    have ht : v i t ≠ 0 := by
      unfold t
      rw [map_prod]
      exact Finset.prod_ne_zero_iff.mpr fun j _ => he j.1 j.2
    refine ⟨c + ((z i - v i c) / v i t) • t,?_⟩
    intro j hj
    rw [map_add, map_smul, smul_eq_mul]
    rcases Finset.mem_insert.mp hj with rfl | hj
    · rw [div_mul_cancel₀ _ ht, add_sub_cancel]
    · have hz : v j t = 0 := by
        unfold t
        rw [map_prod]
        exact Finset.prod_eq_zero (Finset.mem_attach s ⟨j,hj⟩) (hd j hj)
      rw [hz, mul_zero, add_zero, hc j hj]

def jump (v : (σ × Bool) → C →ₐ[K] K) : C →ₗ[K] (σ → K) :=
  LinearMap.pi fun z => (v (z,true)).toLinearMap - (v (z,false)).toLinearMap

theorem jump_onto [Finite σ] (v : (σ × Bool) → C →ₐ[K] K) (hv : Injective v) :
    Surjective (jump v) := by
  classical
  let _ := Fintype.ofFinite σ
  intro f
  let z (p : σ × Bool) := if p.2 then f p.1 else 0
  obtain ⟨c,hc⟩ := interpolate v hv z Finset.univ
  refine ⟨c,funext fun j => ?_⟩
  change v (j,true) c - v (j,false) c = _
  rw [hc _ (Finset.mem_univ _), hc _ (Finset.mem_univ _)]
  exact sub_zero _

end WP.AlgebraicGeometry.MarkedCurves.BranchTrace
