import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualOriginFNIntrinsicDerivative
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv

/-! The physical twist contractions give the local inverse of an original
strictly differentiable intrinsic FN coordinate map. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open scoped BigOperators

namespace WP.V5.Brownian.BC

local notation "LogCoord(" κ ")" => ((Fin 2 × κ) → ℝ)
local notation "FNCoord(" ι ")" => ((ι → ℝ) × (ι → ℝ))

/-- The actual intrinsic-to-FN chart has a strictly differentiable local
inverse whenever the physical cuff vectors have their literal FN speeds. -/
theorem exists_actual_origin_log_ratio_fn_local_inverse {κ ι : Type*}
    [Fintype κ] [DecidableEq κ] [Fintype ι] (hcard : Fintype.card κ = Fintype.card ι)
    (f : LogCoord(κ) → FNCoord(ι)) (x : LogCoord(κ)) (A : LogCoord(κ) →L[ℝ] FNCoord(ι))
    (hA : HasStrictFDerivAt f A x) (V : (ι → ℝ) →ₗ[ℝ] LogCoord(κ))
    (s : ι → ℝ) (hs : ∀ i, (s i) ^ 2 = 1)
    (hContract : ∀ (a : ι → ℝ) v,
      (actualOriginLogLambdaMatrix κ).toBilin' (V a) v = ∑ j, (s j * a j) * (A v).1 j)
    (hL : ∀ a, (A (V a)).1 = 0) (hT : ∀ a, (A (V a)).2 = a) :
    ∃ (H : OpenPartialHomeomorph (LogCoord(κ)) (FNCoord(ι)))
      (D : LogCoord(κ) ≃L[ℝ] FNCoord(ι)),
      (H : LogCoord(κ) → FNCoord(ι)) = f ∧ x ∈ H.source ∧ f x ∈ H.target ∧
      (D : LogCoord(κ) →L[ℝ] FNCoord(ι)) = A ∧
      HasStrictFDerivAt H.symm (D.symm : FNCoord(ι) →L[ℝ] LogCoord(κ)) (f x) := by
  let L := (LinearMap.fst ℝ (ι → ℝ) (ι → ℝ)).comp A.toLinearMap
  let T := (LinearMap.snd ℝ (ι → ℝ) (ι → ℝ)).comp A.toLinearMap
  have hProd : L.prod T = A.toLinearMap := LinearMap.ext fun v => Prod.ext rfl rfl
  have hBij := actual_origin_log_ratio_to_fn_differential_bijective hcard L T V s hs
    hContract hL hT
  rw [hProd] at hBij
  let D := ContinuousLinearEquiv.ofBijective A (LinearMap.ker_eq_bot.mpr hBij.1)
    (LinearMap.range_eq_top.mpr hBij.2)
  have hD : (D : LogCoord(κ) →L[ℝ] FNCoord(ι)) = A :=
    ContinuousLinearEquiv.coe_ofBijective _ _ _
  have hDA : HasStrictFDerivAt f (D : LogCoord(κ) →L[ℝ] FNCoord(ι)) x := hD ▸ hA
  exact ⟨hDA.toOpenPartialHomeomorph f,D,hDA.toOpenPartialHomeomorph_coe,
    hDA.mem_toOpenPartialHomeomorph_source,hDA.image_mem_toOpenPartialHomeomorph_target,hD,
    hDA.to_localInverse⟩

end WP.V5.Brownian.BC
