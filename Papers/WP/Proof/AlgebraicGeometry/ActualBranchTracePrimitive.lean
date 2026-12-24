import Papers.WP.Proof.AlgebraicGeometry.ActualValuationPrimitiveColumn
import Papers.WP.Proof.AlgebraicGeometry.ActualBranchTraceLocalCriterion

/-! A primitive vector in the reduction of a free module over a valuation chart. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Module Function TensorProduct

namespace WP.AlgebraicGeometry.MarkedCurves.BranchTrace

variable {V R S : Type} [CommRing V] [IsDomain V] [ValuationRing V]
    [CommRing R] [CommRing S] [Algebra V R] [Algebra R S]
    (hf : ∀ r : R, ∃ (d : V) (u : R), algebraMap R S u ≠ 0 ∧ algebraMap V R d * u = r)

include hf in
theorem primitive_column {ι : Type} [Finite ι] (w : ι → R) (i : ι) (hi : w i ≠ 0) :
    ∃ (d : V) (z : ι → R), d ≠ 0 ∧ (∃ j, algebraMap R S (z j) ≠ 0) ∧
      ∀ k, algebraMap V R d * z k = w k := by
  choose d u hu he using fun k => hf (w k)
  have hd : d i ≠ 0 := by
    intro h
    exact hi (by rw [← he, h, map_zero, zero_mul])
  have hinj := IsFractionRing.injective V (FractionRing V)
  obtain ⟨j,v,hj,hv,e⟩ := actualValuationColumn_normalize V
    (fun k => algebraMap V (FractionRing V) (d k)) i (by simpa using hinj.ne hd)
  refine ⟨d j, fun k => algebraMap V R (v k) * u k,
    fun h => hj (by rw [h,map_zero]),⟨j,by simpa [hv] using hu j⟩,fun k => ?_⟩
  have ht : d j * v k = d k := by
    apply hinj
    rw [map_mul,mul_comm]
    exact e k
  rw [← mul_assoc, ← map_mul, ht, he]

include hf in
theorem primitive_element {A : Type} [CommRing A] [Algebra R A]
    [Free R A] [Module.Finite R A] (a : A) (ha : a ≠ 0) :
    ∃ (d : V) (u : A), d ≠ 0 ∧ ((1 : S) ⊗ₜ[R] u) ≠ 0 ∧ algebraMap V R d • u = a := by
  classical
  let b := Free.chooseBasis R A
  obtain ⟨i,hi⟩ : ∃ i, b.equivFun a i ≠ 0 := by
    by_contra! h
    apply ha
    exact b.equivFun.injective (by rw [map_zero]; exact funext h)
  obtain ⟨d,z,hd,⟨j,hj⟩,hz⟩ := primitive_column hf (b.equivFun a) i hi
  refine ⟨d,b.equivFun.symm z,hd,?_,b.equivFun.injective ?_⟩
  · intro h
    have h' := DFunLike.congr_fun (congrArg (b.baseChange S).repr h) j
    rw [Basis.baseChange_repr_tmul, Algebra.smul_def, mul_one, map_zero] at h'
    apply hj
    change algebraMap R S (b.equivFun (b.equivFun.symm z) j) = 0 at h'
    rwa [LinearEquiv.apply_symm_apply] at h'
  · rw [map_smul, LinearEquiv.apply_symm_apply]
    exact funext hz

end WP.AlgebraicGeometry.MarkedCurves.BranchTrace
