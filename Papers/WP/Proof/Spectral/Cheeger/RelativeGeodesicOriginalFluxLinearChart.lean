import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicActualFluxWeightRemainder

/-! The oriented area and weight remainder transform by the actual
determinant when a local graph chart rotates the original plane. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
open Function MeasureTheory Set

namespace WP.Spectral.RelativeGeodesic

private def originalTimeCoordinateLinearMap (E : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) :
    (ℝ × (ℝ × ℝ)) →L[ℝ] (ℝ × (ℝ × ℝ)) :=
  (ContinuousLinearMap.id ℝ ℝ).prodMap E

/-- The time-integrated one-form in a linear coordinate change is the
pullback of the same original one-form. -/
theorem integrated_poincare_flux_linear_chart
    (E : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ))
    (x y : ℝ × (ℝ × ℝ) → ℝ) (hx : Differentiable ℝ x) (hy : Differentiable ℝ y)
    (p v : ℝ × ℝ) :
    let T (q : ℝ × (ℝ × ℝ)) := (q.1,E q.2)
    integratedPoincareFlux (x ∘ T) (y ∘ T) v p = integratedPoincareFlux x y (E v) (E p) := by
  let T := originalTimeCoordinateLinearMap E
  change integratedPoincareFlux (x ∘ T) (y ∘ T) v p = _
  unfold integratedPoincareFlux
  apply intervalIntegral.integral_congr
  intro t _
  have hT := T.hasFDerivAt (x := (t,p))
  have hComp := poincare_pullback_density_comp x y T (t,p) (1,0) (0,v)
    (hx (T (t,p))) (hy (T (t,p))) hT.differentiableAt
  rw [hT.fderiv] at hComp
  change _ = poincarePullbackDensity x y (1,E 0) (0,E v) (t,E p) at hComp
  rwa [map_zero] at hComp

/-- The spatial area density pulls back by the signed determinant of
the actual linear coordinate change. -/
theorem poincare_spatial_density_linear_chart
    (E : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ))
    (x y : ℝ × (ℝ × ℝ) → ℝ) (hx : Differentiable ℝ x) (hy : Differentiable ℝ y)
    (t : ℝ) (p : ℝ × ℝ) :
    let T (q : ℝ × (ℝ × ℝ)) := (q.1,E q.2)
    poincarePullbackDensity (x ∘ T) (y ∘ T) (0,(1,0)) (0,(0,1)) (t,p) =
      E.det * poincarePullbackDensity x y (0,(1,0)) (0,(0,1)) (t,E p) := by
  let T := originalTimeCoordinateLinearMap E
  let X (v : ℝ × ℝ) := x (t,v)
  let Y (v : ℝ × ℝ) := y (t,v)
  let H := ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ)
  have hInput (p : ℝ × ℝ) : HasFDerivAt (fun z : ℝ × ℝ => (t,z)) H p :=
    (hasFDerivAt_const t p).prodMk (hasFDerivAt_id p)
  have hComparison (a b q : ℝ × ℝ) :
      poincarePullbackDensity X Y a b q = poincarePullbackDensity x y (0,a) (0,b) (t,q) := by
    have h := poincare_pullback_density_comp x y (fun z : ℝ × ℝ => (t,z)) q a b
      (hx (t,q)) (hy (t,q)) (hInput q).differentiableAt
    rw [(hInput q).fderiv] at h
    exact h
  change poincarePullbackDensity (x ∘ T) (y ∘ T) (0,(1,0)) (0,(0,1)) (t,p) = _
  have hT := T.hasFDerivAt (x := (t,p))
  have hComp := poincare_pullback_density_comp x y T (t,p) (0,(1,0)) (0,(0,1))
    (hx (T (t,p))) (hy (T (t,p))) hT.differentiableAt
  rw [hT.fderiv] at hComp
  have he := poincare_pullback_density_linear_directions X Y (E p) E
  rw [hComparison,hComparison] at he
  exact hComp.trans he

/-- The weight-derivative two-form, before division by the original
area density, also pulls back by the same signed determinant. -/
theorem weighted_poincare_flux_remainder_linear_chart
    (E : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ))
    (W : ℝ × ℝ → ℝ) (hW : Differentiable ℝ W)
    (x y : ℝ × (ℝ × ℝ) → ℝ) (hx : ContDiff ℝ 1 x) (hy : ContDiff ℝ 1 y)
    (hPos : ∀ p, y p ≠ 0) (p : ℝ × ℝ) :
    let T (q : ℝ × (ℝ × ℝ)) := (q.1,E q.2)
    let X := x ∘ T
    let Y := y ∘ T
    fderiv ℝ (W ∘ E) p (1,0) * integratedPoincareFlux X Y (0,1) p -
        fderiv ℝ (W ∘ E) p (0,1) * integratedPoincareFlux X Y (1,0) p =
      E.det * (fderiv ℝ W (E p) (1,0) * integratedPoincareFlux x y (0,1) (E p) -
        fderiv ℝ W (E p) (0,1) * integratedPoincareFlux x y (1,0) (E p)) := by
  let T (q : ℝ × (ℝ × ℝ)) := (q.1,E q.2)
  have hF (v : ℝ × ℝ) : integratedPoincareFlux (x ∘ T) (y ∘ T) v p =
      integratedPoincareFlux x y (E v) (E p) :=
    integrated_poincare_flux_linear_chart E x y (hx.differentiable one_ne_zero)
      (hy.differentiable one_ne_zero) p v
  obtain ⟨β,hβ⟩ := integrated_poincare_flux_is_continuous_linear x y hx hy hPos (E p)
  let D := (fderiv ℝ W (E p)).prod β
  have hDet := LinearMap.det_comp D.toLinearMap E.toLinearMap
  change (D.comp E).det = D.det * E.det at hDet
  rw [original_realPair_det (D.comp E),original_realPair_det D,mul_comm _ E.det] at hDet
  have hDW := (hW (E p)).hasFDerivAt.comp p (E.hasFDerivAt (x := p))
  change fderiv ℝ (W ∘ E) p (1,0) * integratedPoincareFlux (x ∘ T) (y ∘ T) (0,1) p -
        fderiv ℝ (W ∘ E) p (0,1) * integratedPoincareFlux (x ∘ T) (y ∘ T) (1,0) p = _
  rw [hDW.fderiv,hF,hF,← hβ,← hβ,← hβ,← hβ]
  exact hDet

end WP.Spectral.RelativeGeodesic
