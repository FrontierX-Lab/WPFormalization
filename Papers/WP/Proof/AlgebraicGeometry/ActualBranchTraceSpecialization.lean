import Mathlib.RingTheory.HopkinsLevitzki
import Papers.WP.Proof.AlgebraicGeometry.ActualFiniteFreeReducedFibreDiscriminant
import Papers.WP.Proof.AlgebraicGeometry.ActualPencilWeightedTraceDimension

/-! A bound on the normalization quotient using trace functionals on a special fibre. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Module Function TensorProduct

namespace WP.AlgebraicGeometry.MarkedCurves.BranchTrace

variable {K : Type} [Field K]

variable [IsAlgClosed K]

theorem nil_of_points {A : Type} [CommRing A] [Algebra K A] [Module.Finite K A]
    (x : A) (h : ∀ u : A →ₐ[K] K, u x = 0) : IsNilpotent x := by
  change x ∈ nilradical A
  rw [nilradical_eq_sInf, Ideal.mem_sInf]
  intro I hI
  let _ : I.IsPrime := hI
  let _ : IsArtinianRing A := isArtinian_of_tower K inferInstance
  let _ : I.IsMaximal := Ideal.IsPrime.isMaximal' (show I.IsPrime from hI)
  let _ := Ideal.Quotient.field I
  let e : (A ⧸ I) →ₐ[K] K := IsAlgClosed.lift
  have he : Injective e := e.injective
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  apply he
  rw [map_zero]
  exact h (e.comp (Ideal.Quotient.mkₐ K I))

variable {R C : Type} [CommRing R] [CommRing C] [Algebra K R] [Algebra R C]
    [Algebra K C] [IsScalarTower K R C] [Free R C] [Module.Finite R C]
    (ρ : R →ₐ[K] K)

theorem trace_zero (c : C)
    (h : ∀ u : C →ₐ[K] K, (∀ r, u (algebraMap R C r) = ρ r) → u c = 0) :
    ρ (Algebra.trace R C c) = 0 := by
  let : Algebra R K := ρ.toRingHom.toAlgebra
  have ha (r : R) : ((1 : K) ⊗ₜ[R] algebraMap R C r) =
      algebraMap K (K ⊗[R] C) (ρ r) := by
    rw [Algebra.algebraMap_eq_smul_one, ← smul_tmul]
    change (r • (1 : K)) ⊗ₜ[R] (1 : C) = (ρ r) ⊗ₜ[R] (1 : C)
    rw [Algebra.smul_def, mul_one]
    rfl
  have hn : IsNilpotent ((1 : K) ⊗ₜ[R] c) := by
    apply nil_of_points (K := K)
    intro v
    let u : C →ₐ[K] K := {
      toRingHom := v.toRingHom.comp
        (Algebra.TensorProduct.includeRight (R := R) (A := K) (B := C)).toRingHom
      commutes' := by
        intro k
        change v ((1 : K) ⊗ₜ[R] algebraMap K C k) = _
        rw [IsScalarTower.algebraMap_apply K R C, ha, v.commutes, ρ.commutes]
        rfl
    }
    apply h u
    intro r
    change v ((1 : K) ⊗ₜ[R] algebraMap R C r) = ρ r
    rw [ha, v.commutes, Algebra.algebraMap_self_apply]
  have ht := (Algebra.isNilpotent_trace_of_isNilpotent (R := K) hn).eq_zero
  rw [Algebra.trace_apply, ← Algebra.baseChange_lmul, LinearMap.trace_baseChange] at ht
  exact ht

end WP.AlgebraicGeometry.MarkedCurves.BranchTrace
