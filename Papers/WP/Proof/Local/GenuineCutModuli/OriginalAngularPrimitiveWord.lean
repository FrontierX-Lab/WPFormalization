import Papers.WP.Proof.Local.GenuineCutModuli.ActualCuffLiftedPhase

/-! A real angular comparison remembers the signed primitive of the
original physical cuff, in the original based deck comparison. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Local.MarkedReference

open WP.Geometry.HyperbolicModel

/-- The affine map of genuine cuff circles determines the corresponding
signed deck word on the two exact complete lifts. -/
theorem original_signed_primitive_of_angular_projection
    (Δ Λ : Subgroup SL(2, ℝ)) [DiscreteTopology Λ] [IsCancelSMul Λ ℍ]
    (u v : ℝ → ℍ) (hu : Continuous u) (hv : Continuous v)
    (G : ℍ ≃ₜ ℍ) (E : Δ ≃* Λ) (a : Δ) (b : Λ)
    (Ls Lt p : ℝ) (hLs : 0 < Ls) (s : ℤ) (hs : s = 1 ∨ s = -1)
    (hE : ∀ d : Δ, ∀ x, G (d • x) = E d • G x)
    (hU : ∀ t, a • u t = u (t + Ls))
    (hV : ∀ t, b • v t = v (t + Lt))
    (hProj : ∀ t, OrbitSurface.projection Λ (G (u t)) =
      OrbitSurface.projection Λ (v (((s : ℝ) * (Lt / Ls)) * t + p))) :
    ∃ d : Λ, E a = d * b * d⁻¹ ∨ E a = d * b⁻¹ * d⁻¹ := by
  let k : ℝ := (s : ℝ) * (Lt / Ls)
  obtain ⟨d,hD⟩ := original_real_curve_lift_from_pointwise_projection Λ
    (fun t => G (u t)) (fun t => v (k * t + p))
    (G.continuous.comp hu) (hv.comp ((continuous_const.mul continuous_id).add continuous_const))
    hProj
  have hD₀ : G (u 0) = d • v p := by
    change G (u 0) = (d : SL(2, ℝ)) • v p
    simpa only [mul_zero,zero_add] using hD 0
  have hDL : G (u (0 + Ls)) = d • v (p + (s : ℝ) * Lt) := by
    have hK : k * (0 + Ls) + p = p + (s : ℝ) * Lt := by
      dsimp only [k]
      rw [zero_add,mul_assoc,div_mul_cancel₀ _ hLs.ne',add_comm]
    exact (hD (0 + Ls)).trans (congrArg (fun t => d • v t) hK)
  have hA : E a • (d • v p) = d • v (p + (s : ℝ) * Lt) := by
    rw [← hD₀,← hE,hU,hDL]
  refine ⟨d,?_⟩
  rcases hs with hs | hs
  · left
    apply IsCancelSMul.right_cancel _ _ (d • v p)
    rw [hA,mul_smul,mul_smul,inv_smul_smul]
    simp only [hs,Int.cast_one,one_mul,← hV]
  · right
    apply IsCancelSMul.right_cancel _ _ (d • v p)
    rw [hA,mul_smul,mul_smul,inv_smul_smul]
    simp only [hs,Int.cast_neg,Int.cast_one,neg_one_mul]
    have hInv : v (p + -Lt) = b⁻¹ • v p := by
      apply IsCancelSMul.left_cancel b
      rw [smul_inv_smul,hV]
      congr 1
      ring
    rw [hInv]

end WP.V5.Local.MarkedReference
