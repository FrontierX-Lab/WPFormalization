import Papers.WP.Proof.AlgebraicGeometry.ActualFirstOrderSmoothingTest

/-! First-order smoothing with a prescribed singular point. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open TensorProduct Module
open scoped TensorProduct

namespace WP.AlgebraicGeometry.MarkedCurves.SocleLift.Smoothing

variable {A B E D P K : Type} [CommRing A] [CommRing B] [CommRing D] [CommRing E]
    [CommRing P] [Field K]

variable {J : Type} [AddCommGroup J] [Module P J] [Module.Finite P J]
    [Algebra P B] [Algebra B E] [Algebra P E] [IsScalarTower P B E]
    [Module.Flat B E] [IsNoetherianRing B]

/-- A relation functional over an étale neighbourhood descends with the same
value at the marked point and the same globally prescribed socle value. -/
theorem descend_value (v : E →+* K) (hv : Function.Surjective (v.comp (algebraMap B E)))
    (x : J) (d : J →ₗ[P] E) (hd : d x = 1)
    (w : J →ₗ[P] B) (hw : w x = 1) :
    ∃ t : J →ₗ[P] B, t x = 1 ∧ ∀ a, v (algebraMap B E (t a)) = v (d a) := by
  classical
  let _ : Module.FinitePresentation B (B ⊗[P] J) := Module.finitePresentation_of_finite _ _
  obtain ⟨m,a,b,he⟩ :=
    Module.Flat.exists_factorization_of_finitePresentation (LinearMap.liftBaseChange B d)
  choose u hu using fun i => hv (v (b (Finsupp.single i 1)))
  let f := Finsupp.linearCombination B u
  have hf (z : Fin m →₀ B) : v (algebraMap B E (f z)) = v (b z) := by
    induction z using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb => simp only [map_add, ha, hb]
    | single i c =>
      rw [← Finsupp.smul_single_one,map_smul f,map_smul b,smul_eq_mul,Algebra.smul_def,
        map_mul,map_mul,map_mul,show f (Finsupp.single i 1) = u i from by simp [f]]
      exact congrArg (_ * ·) (hu i)
  let t := TensorProduct.AlgebraTensorModule.curry (f.comp a) 1
  have ht (z : J) : v (algebraMap B E (t z)) = v (d z) := by
    change v (algebraMap B E (f (a (1 ⊗ₜ[P] z)))) = _
    rw [hf, ← LinearMap.comp_apply, ← he, LinearMap.liftBaseChange_tmul, one_smul]
  refine ⟨t + (1 - t x) • w,?_,?_⟩
  · simp [hw]
  intro z
  simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, map_add, map_mul,
    map_sub, map_one, ht, hd, sub_self,zero_mul,add_zero]

end WP.AlgebraicGeometry.MarkedCurves.SocleLift.Smoothing
