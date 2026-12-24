import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.ActualNestedEndBandFactor

/-! The exact original nested reference identity passes to the common
signed physical period while preserving both model defect rows. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set ContinuousLinearMap
open scoped MatrixGroups UpperHalfPlane ComplexConjugate

namespace WP.V5.Spectral.SchulzeExact

open WP.Geometry.HyperbolicModel WP.V5.Task2.CriticalMoving
open WP.V5.Task2.CriticalMoving.ActualOperator WP.V5.Task2.CriticalMoving.PartialSpectral
open WP.V5.Spectral.ModelZeta

set_option maxHeartbeats 1500000 in
-- Compression and the two model factorizations use the same real observer.
/-- The original nested model comparison is exactly its signed physical
fixed-space end product, at every existing actual original inverse. -/
theorem actual_signed_nested_end_factor
    (H G : Subgroup SL(2, ℝ)) [DiscreteTopology H] [IsCancelSMul H ℍ]
    [DiscreteTopology G] [IsCancelSMul G ℍ]
    (g : SL(2, ℝ)) (hH : H = Subgroup.zpowers g)
    (gG : GraphSingleValued (closedDifferentialGraph G))
    (gH : GraphSingleValued (closedDifferentialGraph H))
    (hG₀ : IsResolventAt (laplacian G gG) (-1)) (hH₀ : IsResolventAt (laplacian H gH) (-1))
    (z : ℂ) (hz : z ∈ rightHalfPlane (1/2))
    (hGz : IsResolventAt (laplacian G gG) (z * (1 - z)))
    {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]
    (T U D D' : ActualPDE.L2Space G →L[ℂ] ActualPDE.L2Space H)
    (C : ActualPDE.L2Space H →L[ℂ] ActualPDE.L2Space G)
    (J : ActualPDE.L2Space H →L[ℂ] ActualPDE.L2Space H) (hJ : J.adjoint = J)
    (V : ActualPDE.L2Space G →L[ℂ] X) (E : ActualPDE.L2Space H →ₗᵢ[ℂ] Y)
    (K K' : X →L[ℂ] Y)
    (hD : let R₀ := partialResolvent (laplacian G gG) (-1)
      let S := partialResolvent (laplacian H gH) (z*(1-z))
      E.toContinuousLinearMap.comp (J.comp (S.comp D)) = K.comp (V.comp R₀))
    (hD' : let R₀ := partialResolvent (laplacian G gG) (-1)
      let S := partialResolvent (laplacian H gH) ((conj z)*(1-(conj z)))
      E.toContinuousLinearMap.comp (J.comp (S.comp D')) = K'.comp (V.comp R₀))
    (hK : ∀ u : X, E (E.toContinuousLinearMap.adjoint (K u)) = K u)
    (hK' : ∀ u : X, E (E.toContinuousLinearMap.adjoint (K' u)) = K' u)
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
    let L := J.comp (T.comp (R.comp (U.adjoint.comp J))) - J.comp (S.comp J)
    E.toContinuousLinearMap.comp (L.comp E.toContinuousLinearMap.adjoint) =
      K.comp (V.comp (R.comp (V.adjoint.comp K'.adjoint))) := by
  let e := E.toContinuousLinearMap
  let R₀ := partialResolvent (laplacian G gG) (-1)
  let S := partialResolvent (laplacian H gH) (z*(1-z))
  let S' := partialResolvent (laplacian H gH) ((conj z)*(1-(conj z)))
  let K₀ := e.adjoint.comp K
  let K₀' := e.adjoint.comp K'
  have hEI (v : ActualPDE.L2Space H) : e.adjoint (E v) = v := by
    exact congrArg (fun A : ActualPDE.L2Space H →L[ℂ] ActualPDE.L2Space H => A v) E.adjoint_comp_self
  have h₀ : J.comp (S.comp D) = K₀.comp (V.comp R₀) := by
    apply ContinuousLinearMap.ext
    intro f
    have h := congrArg (fun M : ActualPDE.L2Space G →L[ℂ] Y => e.adjoint (M f)) hD
    change e.adjoint (E (J (S (D f)))) = e.adjoint (K (V (R₀ f))) at h
    rw [hEI] at h
    exact h
  have h₀' : J.comp (S'.comp D') = K₀'.comp (V.comp R₀) := by
    apply ContinuousLinearMap.ext
    intro f
    have h := congrArg (fun M : ActualPDE.L2Space G →L[ℂ] Y => e.adjoint (M f)) hD'
    change e.adjoint (E (J (S' (D' f)))) = e.adjoint (K' (V (R₀ f))) at h
    rw [hEI] at h
    exact h
  have hF := actual_nested_end_factor_of_band_kernels H G g hH gG gH hG₀ hH₀ z hz hGz
    T U D D' C J hJ V K₀ K₀' h₀ h₀' hC hNested
  dsimp only at hF ⊢
  rw [hF]
  have hAdj : K₀'.adjoint = K'.adjoint.comp e := by
    simp only [K₀',adjoint_comp,adjoint_adjoint]
  have hRight (v : Y) : K'.adjoint (e (e.adjoint v)) = K'.adjoint v := by
    have hEq : e.comp (e.adjoint.comp K') = K' := by
      exact ContinuousLinearMap.ext hK'
    have h := congrArg (fun A : X →L[ℂ] Y => A.adjoint v) hEq
    simpa only [adjoint_comp,adjoint_adjoint,comp_apply] using h
  rw [hAdj]
  apply ContinuousLinearMap.ext
  intro v
  dsimp only [ContinuousLinearMap.comp_apply,K₀]
  have hEnt : K'.adjoint (e (E.toContinuousLinearMap.adjoint v)) = K'.adjoint v := hRight v
  rw [hEnt]
  exact hK _

end WP.V5.Spectral.SchulzeExact
