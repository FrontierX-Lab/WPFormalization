import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.ActualReferenceEndOperators
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.ActualCyclicModelResolvent

/-! The two true reference differential defects factor the original
nested end Green comparison through its one compact measured band. -/

noncomputable section
set_option autoImplicit false

open Set Filter InnerProductSpace ContinuousLinearMap
open scoped MatrixGroups UpperHalfPlane ComplexConjugate

namespace WP.V5.Spectral.SchulzeExact

open WP.Geometry.HyperbolicModel WP.V5.Task2.CriticalMoving WP.V5.Spectral.ModelZeta
open WP.V5.Task2.CriticalMoving.ActualOperator WP.V5.Task2.CriticalMoving.PartialSpectral

/-- The true spectral comparison equals the original compact-band
factor when each model factor has been identified on the original graph. -/
theorem actual_nested_end_factor_of_band_kernels
    (H G : Subgroup SL(2, ℝ)) [DiscreteTopology H] [IsCancelSMul H ℍ]
    [DiscreteTopology G] [IsCancelSMul G ℍ]
    (g : SL(2, ℝ)) (hH : H = Subgroup.zpowers g)
    (gG : GraphSingleValued (closedDifferentialGraph G))
    (gH : GraphSingleValued (closedDifferentialGraph H))
    (hG₀ : IsResolventAt (laplacian G gG) (-1)) (hH₀ : IsResolventAt (laplacian H gH) (-1))
    (z : ℂ) (hz : z ∈ rightHalfPlane (1 / 2))
    (hGz : IsResolventAt (laplacian G gG) (z * (1 - z)))
    {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
    (T U D D' : ActualPDE.L2Space G →L[ℂ] ActualPDE.L2Space H)
    (C : ActualPDE.L2Space H →L[ℂ] ActualPDE.L2Space G)
    (J : ActualPDE.L2Space H →L[ℂ] ActualPDE.L2Space H) (hJ : J.adjoint = J)
    (V : ActualPDE.L2Space G →L[ℂ] X) (K K' : X →L[ℂ] ActualPDE.L2Space H)
    (hD : let R₀ := partialResolvent (laplacian G gG) (-1)
      let S := partialResolvent (laplacian H gH) (z*(1-z))
      J.comp (S.comp D) = K.comp (V.comp R₀))
    (hD' : let R₀ := partialResolvent (laplacian G gG) (-1)
      let S := partialResolvent (laplacian H gH) ((conj z)*(1-(conj z)))
      J.comp (S.comp D') = K'.comp (V.comp R₀))
    (hC : let R₀ := partialResolvent (laplacian G gG) (-1)
      let S₀ := partialResolvent (laplacian H gH) (-1)
      R₀.comp C = -(S₀.adjoint.comp D').adjoint)
    (hNested : let β := z*(1-z)
      let R := partialResolvent (laplacian G gG) β
      let S := partialResolvent (laplacian H gH) β
      let L := ContinuousLinearMap.id ℂ (ActualPDE.L2Space G) + (β+1) • R
      let N := ContinuousLinearMap.id ℂ (ActualPDE.L2Space H) + (β+1) • S
      J.comp (T.comp (R.comp (U.adjoint.comp J))) - J.comp (S.comp J) =
        -(J.comp (S.comp (D.comp (L.comp (C.comp (N.comp J))))))) :
    let β := z*(1-z)
    let R := partialResolvent (laplacian G gG) β
    let S := partialResolvent (laplacian H gH) β
    J.comp (T.comp (R.comp (U.adjoint.comp J))) - J.comp (S.comp J) =
      K.comp (V.comp (R.comp (V.adjoint.comp K'.adjoint))) := by
  dsimp only
  let A := laplacian G gG
  let B := laplacian H gH
  let β := z*(1-z)
  let R₀ := partialResolvent A (-1)
  let S₀ := partialResolvent B (-1)
  let R := partialResolvent A β
  let S := partialResolvent B β
  let Sbar := partialResolvent B ((conj z)*(1-(conj z)))
  let L := ContinuousLinearMap.id ℂ (ActualPDE.L2Space G) + (β+1) • R
  let N := ContinuousLinearMap.id ℂ (ActualPDE.L2Space H) + (β+1) • S
  have hAf : A.IsFormalAdjoint A := by
    have h : IsSelfAdjoint A := laplacian_selfAdjoint G gG
    have hh := A.adjoint_isFormalAdjoint h.dense_domain
    rw [LinearPMap.isSelfAdjoint_def] at h
    rwa [h] at hh
  have hBf : B.IsFormalAdjoint B := by
    have h : IsSelfAdjoint B := laplacian_selfAdjoint H gH
    have hh := B.adjoint_isFormalAdjoint h.dense_domain
    rw [LinearPMap.isSelfAdjoint_def] at h
    rwa [h] at hh
  have hR₀ := partialResolvent_right A (-1) hG₀
  have hR₀L := partialResolvent_left A (-1) hG₀
  have hS₀ := partialResolvent_right B (-1) hH₀
  have hS₀L := partialResolvent_left B (-1) hH₀
  have hR₀Adj : R₀.adjoint = R₀ :=
    formal_adjoint_reference_resolvents A (-1) hAf R₀ R₀ hR₀ (by simpa using hR₀)
  have hHz : IsResolventAt B β := actual_cyclic_model_isResolventAt H g hH gH z hz
  have hzbar : conj z ∈ rightHalfPlane (1 / 2) := by
    change 1 / 2 < (conj z).re
    have h : (1 / 2 : ℝ) < z.re := hz
    simpa only [Complex.conj_re] using h
  have hHzbar := actual_cyclic_model_isResolventAt H g hH gH (conj z) hzbar
  have hβbar : conj β = conj z*(1-conj z) := by simp only [β,map_mul,map_sub,map_one]
  have hSAdj : Sbar.adjoint = S := by
    have h := formal_adjoint_reference_resolvents B β hBf S Sbar
      (partialResolvent_right B β hHz) (by rw [hβbar]; exact partialResolvent_right B _ hHzbar)
    rw [← h,adjoint_adjoint]
  have hL := reference_inverse_comp_shift A (-1) β R₀ R hR₀
    (partialResolvent_right A β hGz) hR₀L (partialResolvent_left A β hGz)
  have hN := reference_inverse_comp_shift B (-1) β S₀ S hS₀
    (partialResolvent_right B β hHz) hS₀L (partialResolvent_left B β hHz)
  have hL₁ : R₀.comp L = R := by simpa only [L,sub_neg_eq_add] using hL.1
  have hL₂ : L.comp R₀ = R := by simpa only [L,sub_neg_eq_add] using hL.2
  have hN₁ : S₀.comp N = S := by simpa only [N,sub_neg_eq_add] using hN.1
  exact hNested.trans (separated_relative_resolvent_compact_kernel_factor J S Sbar N R₀ L R D D' C
    V V K K' hJ hR₀Adj ⟨S₀,hC,hSAdj.trans hN₁.symm⟩ (hL₁.trans hL₂.symm) hL₂ hD hD')

end WP.V5.Spectral.SchulzeExact
