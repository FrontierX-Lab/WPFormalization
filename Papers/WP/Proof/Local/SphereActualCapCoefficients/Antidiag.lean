import Papers.WP.Proof.Local.SpherePlanarAllocation.Weights
import Papers.WP.Proof.Local.SourceRootFunctional.Cusps

/-! Exact stable antidiagonal for actual planar cap cusp vectors. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000
open scoped Classical BigOperators
namespace WP.V5.Stage1.SphereCoefficient
open WP.V5.Stage1.SphereAllocation

def StableCapAntidiag (k n a : ℕ) :=
  {m : Fin k→₀ℕ // m∈(Finset.finsuppAntidiag Finset.univ (n-a)).filter
    (fun m => ∀i,WP.Stable 0 (1+m i))}

instance stableCapAntidiagFintype (k n a : ℕ) : Fintype (StableCapAntidiag k n a) := by
  unfold StableCapAntidiag
  infer_instance

def capVectorAntidiagEquiv (k n a : ℕ) (ha : a≤n) :
    CapCuspVectors k n a ≃ StableCapAntidiag k n a where
  toFun m := ⟨Finsupp.equivFunOnFinite.symm m.val,by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_finsuppAntidiag.mpr ⟨?_,Finset.subset_univ _⟩,?_⟩
    · change (∑i,m.val i)=n-a
      have h := m.property.1
      omega
    · intro i
      change 2<2*0+(1+m.val i)
      have h := m.property.2 i
      omega⟩
  invFun m := ⟨fun i => m.val i,by
    have h := Finset.mem_filter.mp m.property
    refine ⟨?_,?_⟩
    · have hs := (Finset.mem_finsuppAntidiag.mp h.1).1
      change (∑i,m.val i)=n-a at hs
      change (∑i,m.val i)+a=n
      rw [hs,Nat.sub_add_cancel ha]
    · intro i
      change 2 ≤ m.val i
      have hi := h.2 i
      change 2<2*0+(1+m.val i) at hi
      omega⟩
  left_inv m := by
    apply Subtype.ext
    rfl
  right_inv m := by
    apply Subtype.ext
    exact Finsupp.equivFunOnFinite.symm_apply_apply m.val

theorem capVectorAntidiagEquiv_apply (k n a : ℕ) (ha : a≤n)
    (m : CapCuspVectors k n a) (i : Fin k) :
    (capVectorAntidiagEquiv k n a ha m).val i=m.val i := rfl

end WP.V5.Stage1.SphereCoefficient
