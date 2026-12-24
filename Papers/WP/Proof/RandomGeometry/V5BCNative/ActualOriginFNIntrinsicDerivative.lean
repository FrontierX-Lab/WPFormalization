import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualOriginLogLambdaBlocks
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Dual.Basis
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.StdBasis

/-! The physical twist and length contractions can give a nonsingular
intrinsic-to-FN differential directly, before constructing its inverse. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open scoped BigOperators

namespace WP.V5.Brownian.BC

open Module

private theorem actual_fn_cuff_differential_surjective {E Z : Type*}
    [AddCommGroup E] [Module ℝ E] [AddCommGroup Z] [Module ℝ Z]
    (L T : E →ₗ[ℝ] Z) (V : Z →ₗ[ℝ] E) (ω : E →ₗ[ℝ] Dual ℝ E)
    (hω : Function.Injective ω) (b : Z ≃ₗ[ℝ] Dual ℝ Z)
    (hContract : ∀ u, ω (V u) = L.dualMap (b u))
    (hL : ∀ u, L (V u) = 0) (hT : Function.LeftInverse T V) :
    Function.Surjective (L.prod T) := by
  have hSurj : Function.Surjective L := LinearMap.dualMap_injective_iff.mp (by
    intro a b' h
    obtain ⟨u,rfl⟩ := b.surjective a
    obtain ⟨v,rfl⟩ := b.surjective b'
    rw [←hContract,←hContract] at h
    exact congrArg b (hT.injective (hω h)))
  rintro ⟨a,t⟩
  obtain ⟨x,hx⟩ := hSurj a
  refine ⟨x + V (t - T x),Prod.ext ?_ ?_⟩
  · change L (x + V (t - T x)) = a
    rw [map_add,hx,hL,add_zero]
  · change T (x + V (t - T x)) = t
    rw [map_add,hT,add_sub_cancel]

private def actualOriginFNCuffDualEquiv (ι : Type*) [Fintype ι] :
    (ι → ℝ) ≃ₗ[ℝ] Dual ℝ (ι → ℝ) := by
  classical
  exact (Pi.basisFun ℝ ι).dualBasis.equivFun.symm

private theorem actual_origin_fn_cuff_dual_equiv_apply {ι : Type*} [Fintype ι] (a x : ι → ℝ) :
    actualOriginFNCuffDualEquiv ι a x = ∑ j, a j * x j := by
  classical
  let B := Pi.basisFun ℝ ι
  let b := actualOriginFNCuffDualEquiv ι
  have hCoord (j : ι) : (b a) (B j) = a j := by
    have he := congrFun (B.dualBasis.equivFun.apply_symm_apply a) j
    rw [Basis.equivFun_apply,Basis.dualBasis_repr] at he
    exact he
  calc
    (b a) x = (b a) (∑ j, x j • B j) := by
      rw [show (∑ j, x j • B j) = x by
        simpa only [B,Pi.basisFun_repr] using B.sum_repr x]
    _ = ∑ j, a j * x j := by
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [map_smul,hCoord,smul_eq_mul,mul_comm]

private def actualOriginFNCuffSigns {ι : Type*} (s : ι → ℝ) (hs : ∀ i, (s i) ^ 2 = 1) :
    (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ) where
  toFun a i := s i * a i
  invFun a i := s i * a i
  left_inv a := funext fun i => by
    change s i * (s i * a i) = a i
    rw [←mul_assoc,←pow_two,hs,one_mul]
  right_inv a := funext fun i => by
    change s i * (s i * a i) = a i
    rw [←mul_assoc,←pow_two,hs,one_mul]
  map_add' a b := funext fun i => by simp only [Pi.add_apply,mul_add]
  map_smul' c a := funext fun i => by
    simp only [RingHom.id_apply,Pi.smul_apply,smul_eq_mul,mul_left_comm]

/-- For the original intrinsic shape differential, the genuine twist
vectors give precisely the inverse on twist slots. Its physical
contractions with all length differentials force all length slots to
be independent, and therefore the full derivative is invertible. -/
theorem actual_origin_intrinsic_fn_differential_bijective {E ι : Type*} [Fintype ι]
    [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    (L T : E →ₗ[ℝ] (ι → ℝ)) (V : (ι → ℝ) →ₗ[ℝ] E)
    (ω : E →ₗ[ℝ] Dual ℝ E) (hω : Function.Injective ω)
    (hdim : finrank ℝ E = Fintype.card ι + Fintype.card ι)
    (s : ι → ℝ) (hs : ∀ i, (s i) ^ 2 = 1)
    (hContract : ∀ (a : ι → ℝ) x, ω (V a) x = ∑ j, (s j * a j) * L x j)
    (hL : ∀ a, L (V a) = 0) (hT : Function.LeftInverse T V) :
    Function.Bijective (L.prod T) := by
  have hShape : finrank ℝ E = finrank ℝ ((ι → ℝ) × (ι → ℝ)) := by
    rw [Module.finrank_prod,Module.finrank_pi,hdim]
  let b := (actualOriginFNCuffSigns s hs).trans (actualOriginFNCuffDualEquiv ι)
  have hCuff : ∀ a, ω (V a) = L.dualMap (b a) := by
    intro a
    ext x
    rw [LinearMap.dualMap_apply]
    change ω (V a) x = actualOriginFNCuffDualEquiv ι (fun i => s i * a i) (L x)
    rw [actual_origin_fn_cuff_dual_equiv_apply,hContract]
  have hSurj := actual_fn_cuff_differential_surjective L T V ω hω b hCuff hL hT
  exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hShape).mpr hSurj,hSurj⟩

local notation "LogCoord(" κ ")" => ((Fin 2 × κ) → ℝ)

/-- The original cubic form is nondegenerate, so the marked contraction
identities suffice for invertibility of the intrinsic-to-FN derivative. -/
theorem actual_origin_log_ratio_to_fn_differential_bijective {κ ι : Type*}
    [Fintype κ] [DecidableEq κ] [Fintype ι] (hcard : Fintype.card κ = Fintype.card ι)
    (L T : LogCoord(κ) →ₗ[ℝ] (ι → ℝ)) (V : (ι → ℝ) →ₗ[ℝ] LogCoord(κ))
    (s : ι → ℝ) (hs : ∀ i, (s i) ^ 2 = 1)
    (hContract : ∀ (a : ι → ℝ) x,
      (actualOriginLogLambdaMatrix κ).toBilin' (V a) x = ∑ j, (s j * a j) * L x j)
    (hL : ∀ a, L (V a) = 0) (hT : Function.LeftInverse T V) :
    Function.Bijective (L.prod T) := by
  have hDet : (actualOriginLogLambdaMatrix κ).det ≠ 0 := by
    intro h
    have H := actual_origin_log_lambda_matrix_volume κ
    rw [h,Real.sqrt_zero] at H
    exact (ne_of_gt (by positivity : 0 < (2 : ℝ) ^ Fintype.card κ)) H.symm
  have hPair := (Matrix.nondegenerate_of_det_ne_zero hDet).toBilin'
  apply actual_origin_intrinsic_fn_differential_bijective L T V _
    (LinearMap.ker_eq_bot.mp hPair.ker_eq_bot) _ s hs hContract hL hT
  rw [Module.finrank_pi,Fintype.card_prod,Fintype.card_fin,hcard]
  omega

end WP.V5.Brownian.BC
