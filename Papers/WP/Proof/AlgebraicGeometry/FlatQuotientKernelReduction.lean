import Mathlib.RingTheory.Nakayama
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.RingTheory.Smooth.Quotient

/-! A quotient relation over a flat base is determined by its reduction modulo a Jacobson ideal. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.AlgebraicGeometry

/-- For a surjection onto a flat algebra, generators of the reduced kernel generate the original kernel whenever the coefficient ideal extends into the Jacobson radical. -/
theorem flatQuotientKernel_eq_of_reduction
    {A C B : Type*} [CommRing A] [CommRing C] [CommRing B]
    [Algebra A C] [Algebra A B] [Module.Flat A B] [IsNoetherianRing C]
    (g : C →ₐ[A] B) (hg : Function.Surjective g) (m : Ideal A) (I : Ideal C)
    (hI : I ≤ RingHom.ker g.toRingHom)
    (hJacobson : m.map (algebraMap A C) ≤ (⊥ : Ideal C).jacobson)
    (hReduction : RingHom.ker g.toRingHom ≤ I ⊔ m.map (algebraMap A C)) :
    RingHom.ker g.toRingHom = I := by
  let K := RingHom.ker g.toRingHom
  let J := m.map (algebraMap A C)
  have hker : LinearMap.ker g.toLinearMap = K.restrictScalars A := by
    ext x
    simp [K, RingHom.mem_ker]
  have hIntersection : K ⊓ J = J • K := by
    apply Submodule.restrictScalars_injective A
    rw [Ideal.smul_restrictScalars, ← hker, ← LinearMap.ker_inf_smul_top_eq_smul_of_flat m g.toLinearMap hg,
      hker, Ideal.smul_top_eq_map]
    rfl
  apply le_antisymm _ hI
  apply Submodule.le_of_le_smul_of_le_jacobson_bot (IsNoetherian.noetherian K) hJacobson
  calc
    K ≤ (I ⊔ J) ⊓ K := le_inf hReduction le_rfl
    _ = I ⊔ (K ⊓ J) := by rw [sup_inf_assoc_of_le J hI, inf_comm J K]
    _ = I ⊔ J • K := by rw [hIntersection]

end WP.AlgebraicGeometry
