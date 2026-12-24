import Mathlib

/-! Pure two-generator group index lemma, to be discharged on the literal
Hecke actions by the genuine already-proved free source subgroup. -/
noncomputable section
set_option autoImplicit false
namespace WP.V5.Spectral.HeckeIndexTwoProof
variable {G : Type*} [Group G]

lemma involution_conjugates_pair_subgroup (a t : G) (ht : t*t=1)
    (x : G) (hx : x∈Subgroup.closure {a,t*a*t⁻¹}) :
    t*x*t⁻¹∈Subgroup.closure {a,t*a*t⁻¹} := by
  have hti : t⁻¹=t := inv_eq_of_mul_eq_one_right ht
  let K:=Subgroup.closure {a,t*a*t⁻¹}
  refine Subgroup.closure_induction ?_ ?_ ?_ ?_ hx
  · intro y hy
    rcases hy with rfl|rfl
    · exact Subgroup.subset_closure (Or.inr rfl)
    · have he : t*(t*a*t⁻¹)*t⁻¹=a := by rw [hti]; calc
        t*(t*a*t)*t=(t*t)*a*(t*t) := by group
        _=a := by rw [ht,one_mul,mul_one]
      rw [he]
      exact Subgroup.subset_closure (Or.inl rfl)
  · simpa only [mul_one,mul_inv_cancel] using K.one_mem
  · intro x y _hx _hy hx hy
    have he : t*(x*y)*t⁻¹=(t*x*t⁻¹)*(t*y*t⁻¹) := by group
    rw [he]
    exact K.mul_mem hx hy
  · intro x _hx hx
    have he : t*x⁻¹*t⁻¹=(t*x*t⁻¹)⁻¹ := by group
    rw [he]
    exact K.inv_mem hx

lemma involution_pair_two_cosets (a t : G) (ht : t*t=1)
    (x : G) (hx : x∈Subgroup.closure {a,t}) :
    x∈Subgroup.closure {a,t*a*t⁻¹} ∨ t*x∈Subgroup.closure {a,t*a*t⁻¹} := by
  let K:=Subgroup.closure {a,t*a*t⁻¹}
  have hconj:=involution_conjugates_pair_subgroup a t ht
  refine Subgroup.closure_induction ?_ ?_ ?_ ?_ hx
  · intro y hy
    rcases hy with rfl|rfl
    · left; exact Subgroup.subset_closure (Or.inl rfl)
    · right; rw [ht]; exact K.one_mem
  · exact Or.inl K.one_mem
  · intro x y _hx _hy hx hy
    rcases hx with hx|hx <;> rcases hy with hy|hy
    · exact Or.inl (K.mul_mem hx hy)
    · right
      have h:=K.mul_mem (hconj x hx) hy
      have he : (t*x*t⁻¹)*(t*y)=t*(x*y) := by group
      rwa [he] at h
    · right
      have he : t*(x*y)=(t*x)*y := by group
      rw [he]
      exact K.mul_mem hx hy
    · left
      have h:=K.mul_mem (hconj (t*x) hx) hy
      have he : (t*(t*x)*t⁻¹)*(t*y)=x*y := by calc
        (t*(t*x)*t⁻¹)*(t*y)=(t*t)*(x*y) := by group
        _=x*y := by rw [ht,one_mul]
      rwa [he] at h
  · intro x _hx hx
    rcases hx with hx|hx
    · exact Or.inl (K.inv_mem hx)
    · right
      have h:=hconj ((t*x)⁻¹) (K.inv_mem hx)
      have he : t*(t*x)⁻¹*t⁻¹=t*x⁻¹ := by calc
        t*(t*x)⁻¹*t⁻¹=t*x⁻¹*(t*t)⁻¹ := by group
        _=t*x⁻¹ := by rw [ht,inv_one,mul_one]
      rwa [he] at h

/-- Exact relative index2, with only the independent involution and genuine
nonmembership facts needed by the final actual-action application. -/
theorem involution_pair_relIndex_two (a t : G) (ht : t*t=1)
    (hnt : t∉Subgroup.closure {a,t*a*t⁻¹}) :
    (Subgroup.closure {a,t*a*t⁻¹}).relIndex (Subgroup.closure {a,t})=2 := by
  apply Subgroup.relIndex_eq_two_iff_exists_notMem_and'.mpr
  refine ⟨t,Subgroup.subset_closure (Or.inr rfl),hnt,?_⟩
  intro x hx
  exact (involution_pair_two_cosets a t ht x hx).symm

end WP.V5.Spectral.HeckeIndexTwoProof
