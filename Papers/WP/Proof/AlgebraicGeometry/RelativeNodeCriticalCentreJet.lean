import Papers.WP.Proof.AlgebraicGeometry.RelativeNodeCriticalAmbientDiagonal

/-! The original split equation retains its literal quadratic jet after centring at the actual critical diagonal. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Algebra TensorProduct

namespace WP.AlgebraicGeometry

/-- Centring the actual ambient family along its new diagonal preserves the original split product in the actual residue fibre. -/
theorem relativeNodeCriticalCentreJet
    {R A C : Type*} [CommRing R] [CommRing A] [CommRing C] [Algebra R A] [Algebra R C]
    (a : A →ₐ[R] C) (s : Ideal C) (m : Ideal R) (hm : m.map (algebraMap R A) ≤ s.comap a.toRingHom)
    (u v g : A) (hu : a u ∈ s) (hv : a v ∈ s) (hg : a g ∈ s)
    (hFibre : g - u * v ∈ m.map (algebraMap R A)) :
    let T := C ⊗[R] A
    let p := relativeNodeAmbientDiagonal a
    let gT : T := 1 ⊗ₜ[R] g
    gT - algebraMap C T (p gT) -
      relativeNodeAmbientTranslatedCoordinate a u * relativeNodeAmbientTranslatedCoordinate a v ∈
      s.map (algebraMap C T) := by
  intro T p gT
  let U : T := 1 ⊗ₜ[R] u
  let V : T := 1 ⊗ₜ[R] v
  let j : A →ₐ[R] T := Algebra.TensorProduct.includeRight
  let I := s.map (algebraMap C T)
  let q := Ideal.Quotient.mk I
  have hBase : (m.map (algebraMap R A)).map j.toRingHom ≤ I := by
    rw [Ideal.map_map, Ideal.map_le_iff_le_comap]
    intro x hx
    have hxC : algebraMap R C x ∈ s := by
      rw [← a.commutes]
      exact hm (Ideal.mem_map_of_mem (algebraMap R A) hx)
    change j (algebraMap R A x) ∈ I
    rw [j.commutes, IsScalarTower.algebraMap_apply R C T]
    exact Ideal.mem_map_of_mem (algebraMap C T) hxC
  have hOld : gT - U * V ∈ I := by
    have h := hBase (Ideal.mem_map_of_mem j.toRingHom hFibre)
    change j (g - u * v) ∈ I at h
    rw [map_sub, map_mul] at h
    exact h
  have hqOld : q gT = q U * q V := by
    have h := Ideal.Quotient.eq_zero_iff_mem.mpr hOld
    change q (gT - U * V) = 0 at h
    rw [map_sub, map_mul, sub_eq_zero] at h
    exact h
  have hqU : q (algebraMap C T (a u)) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem _ hu)
  have hqV : q (algebraMap C T (a v)) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem _ hv)
  have hqG : q (algebraMap C T (p gT)) = 0 := by
    change q (algebraMap C T (relativeNodeAmbientDiagonal a (1 ⊗ₜ[R] g))) = 0
    rw [relativeNodeAmbientDiagonal_tmul, one_mul]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem _ hg)
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  change q (gT - algebraMap C T (p gT) -
    (U - algebraMap C T (a u)) * (V - algebraMap C T (a v))) = 0
  rw [map_sub, map_sub, map_mul, map_sub, map_sub, hqG, hqU, hqV, sub_zero, sub_zero, sub_zero,
    hqOld, sub_self]

end WP.AlgebraicGeometry
