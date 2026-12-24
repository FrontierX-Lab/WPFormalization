import Papers.WP.Proof.AlgebraicGeometry.ActualPencilFibreSpecialization

/-! Translation of the affine parameter identifies the corresponding tensor fibres. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory IsLocalRing TopologicalSpace
open WP.Geometry.Prestable WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry.MarkedCurves.PencilGrad

open Module TensorProduct Polynomial

variable {K A : Type} [Field K] [CommRing A] [Algebra K A]

theorem factor_eval (f : A) (x : K) {B : Type} [CommRing B] [Algebra K B] (φ : A →+* B)
    (hf : φ f = algebraMap K B x) (hk : ∀ c : K, φ (algebraMap K A c) = algebraMap K B c) :
    letI := (aeval (R := K) f).toRingHom.toAlgebra
    letI := (evalRingHom x).toAlgebra
    ∀ a, (1 : K) ⊗ₜ[Polynomial K] a = (0 : specialization K f x) → φ a = 0 := by
  let _ := (aeval (R := K) f).toRingHom.toAlgebra
  let _ := (evalRingHom x).toAlgebra
  let _ := ((algebraMap K B).comp (evalRingHom x)).toAlgebra
  let _ : IsScalarTower (Polynomial K) K B := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have h : φ.comp (aeval (R := K) f).toRingHom = (algebraMap K B).comp (evalRingHom x) := by
    apply Polynomial.ringHom_ext
    · intro c
      change φ (aeval f (C c : Polynomial K)) = algebraMap K B (eval x (C c))
      rw [aeval_C, eval_C, hk]
    · change φ (aeval f (X : Polynomial K)) = algebraMap K B (eval x X)
      rw [aeval_X, eval_X, hf]
  let ψ : A →ₐ[Polynomial K] B := { __ := φ, commutes' := RingHom.congr_fun h }
  let ρ : K ⊗[Polynomial K] A →ₐ[K] B :=
    Algebra.TensorProduct.lift (Algebra.ofId K B) ψ (fun _ _ => Commute.all _ _)
  intro a ha
  have he : ρ ((1 : K) ⊗ₜ[Polynomial K] a) = ρ 0 := congrArg ρ ha
  unfold ρ at he
  rw [Algebra.TensorProduct.lift_tmul, map_one, one_mul, map_zero] at he
  exact he

theorem reduced_translate (f : A) (x : K) (h : _root_.IsReduced (specialization K f x))
    {z : A} (hz : z = f - algebraMap K A x) :
    _root_.IsReduced (specialization K z 0) := by
  obtain ⟨φ, _, hf, hk, hφ⟩ := specialization_surjective f x
  obtain ⟨ψ, hs, hz', hl, hψ⟩ := specialization_surjective z (0 : K)
  have h1 : φ z = algebraMap K (specialization K f x) 0 := by
    rw [hz, map_sub, hf, hk, sub_self, map_zero]
  have h2 : ψ f = algebraMap K (specialization K z 0) x := by
    rw [show f = z + algebraMap K A x from (eq_sub_iff_add_eq.mp hz).symm, map_add, hz', hl,
      map_zero, zero_add]
  constructor
  intro a ha
  obtain ⟨b,rfl⟩ := hs a
  obtain ⟨n, hn⟩ := ha
  rw [← map_pow, hψ] at hn
  have hb := factor_eval z (0 : K) φ h1 hk _ hn
  rw [map_pow] at hb
  have he : φ b = 0 := IsReduced.eq_zero _ ⟨n,hb⟩
  rw [hφ] at he
  exact factor_eval f x ψ h2 hl _ he

end WP.AlgebraicGeometry.MarkedCurves.PencilGrad
