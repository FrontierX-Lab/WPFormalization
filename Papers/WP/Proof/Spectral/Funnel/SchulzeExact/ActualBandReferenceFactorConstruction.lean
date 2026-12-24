import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.ActualCyclicAreaHilbert
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.ActualReferenceEndGraphKernel
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.SignedPeriodReferenceKernel
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.ReferenceCutoffClosedDomain
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.ActualReferenceEndOperators

/-! The genuine model resolvent and its original cutoff graph identify
one fixed measured factor throughout the spectral half-plane. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory ContinuousLinearMap
open scoped MatrixGroups UpperHalfPlane ContDiff

namespace WP.V5.Spectral.SchulzeExact

open WP.Geometry.HyperbolicModel WP.V5.Task2.CriticalMoving
open WP.V5.Task2.CriticalMoving.ActualOperator WP.V5.Task2.CriticalMoving.PartialSpectral
open WP.V5.Spectral.ModelZeta

set_option maxHeartbeats 2600000 in
-- The compact original graph test identifies the same factor before analytic continuation.
/-- In the original measured model, exact initial rows determine the
fixed signed-area reference factor on the whole right half-plane. -/
theorem actual_fixed_period_reference_factor_of_original_band
    (H G : Subgroup SL(2, ℝ)) [DiscreteTopology H] [IsCancelSMul H ℍ]
    [DiscreteTopology G] [IsCancelSMul G ℍ] (hHG : H ≤ G)
    (g : SL(2, ℝ)) (hH : H = Subgroup.zpowers g)
    (gG : GraphSingleValued (closedDifferentialGraph G))
    (gH : GraphSingleValued (closedDifferentialGraph H))
    (hG₀ : IsResolventAt (laplacian G gG) (-1))
    (V : Set ℍ) (hV : IsOpen V)
    (hSat : OrbitSurface.projection H ⁻¹' (OrbitSurface.projection H '' V) = V)
    (hFibre : ∀ x ∈ V, ∀ y ∈ V, OrbitSurface.projection G x = OrbitSurface.projection G y →
      OrbitSurface.projection H x = OrbitSurface.projection H y)
    (χ : OrbitSurface H → ℝ) (hχ : ActualEndReferenceCutoff H G hHG V χ)
    (T D : ActualPDE.L2Space G →L[ℂ] ActualPDE.L2Space H)
    (hT : ∀ f : ActualPDE.L2Space G, T f =ᵐ[ActualPDE.surfaceArea H]
      fun x => (χ x : ℂ) * f (SubgroupLoops.inclusion H G hHG x))
    (hDef : let A := laplacian G gG
      let B := laplacian H gH
      let R₀ := partialResolvent A (-1)
      ∀ f : ActualPDE.L2Space G, ∃ h : T (R₀ f) ∈ B.domain,
        B ⟨T (R₀ f),h⟩ = T (A ⟨R₀ f,(partialResolvent_right A (-1) hG₀ f).choose⟩) + D f)
    (ell A B C : ℝ) (he : 0 ≤ ell) (hA : 0 < A) (hAB : A ≤ B) (hCA : C < A)
    (hOpening : ell = 0 → C < A / 2 ∧ C < 1)
    {p : ℝ × ℝ → ℍ} {U : Set ℝ} (P : ActualCyclicAreaData H p U)
    (κ J : ℝ → ℝ) (hκ : ContDiff ℝ 2 κ) (hκK : HasCompactSupport (deriv κ))
    (hκBand : tsupport (deriv κ) ⊆ Icc A B) (hJ : ∀ b > C, J b = 0)
    (hW : ∀ r : ℝ, 1 < r → ∃ W : ℝ → ℝ,
      ∀ b ≤ C, ∀ a ∈ Icc A B, ∀ t v : ℝ,
        ‖pinchingSeparatedGreenRow (r : ℂ) ell a b (t-v)‖ +
          ‖pinchingSeparatedNormalRow (r : ℂ) ell a b (t-v)‖ ≤ W b)
    (hRead : ∀ r : ℝ, 1 < r →
      ∀ᵐ x ∂literalPinchingFullArea.restrict (U ×ˢ (univ : Set ℝ)), x.1 ≤ C →
      ∀ᵐ y ∂literalPinchingFullArea.restrict (U ×ˢ (univ : Set ℝ)), y.1 ∈ Icc A B →
        orbitHyperbolicGreenKernel H (r : ℂ) (OrbitSurface.projection H (p x))
          (OrbitSurface.projection H (p y)) = pinchingSeparatedGreenRow (r : ℂ) ell y.1 x.1 (y.2-x.2))
    (θ : OrbitSurface H → ℝ) (hθ : Continuous θ)
    (M : ActualPDE.L2Space H →L[ℂ] ActualPDE.L2Space H) (hMAdj : M.adjoint = M)
    (hM : ∀ f : ActualPDE.L2Space H, M f =ᵐ[OrbitSurface.area H] fun x => (θ x : ℂ) * f x)
    (hθCell : ∀ᵐ x ∂literalPinchingFullArea.restrict (U ×ˢ (univ : Set ℝ)),
      θ (OrbitSurface.projection H (p x)) = J x.1)
    (E : ActualPDE.L2Space H →ₗᵢ[ℂ] Lp ℂ 2 (literalPinchingFullArea.restrict (U ×ˢ (univ : Set ℝ))))
    (hESurj : Function.Surjective E)
    (hE : ∀ f : ActualPDE.L2Space H, E f =ᵐ[literalPinchingFullArea.restrict (U ×ˢ (univ : Set ℝ))]
      fun x => f (OrbitSurface.projection H (p x)))
    (I : Lp ℂ 2 (literalPinchingFullArea.restrict (U ×ˢ (univ : Set ℝ))) →ₗᵢ[ℂ]
      Lp ℂ 2 literalPinchingFullArea)
    (hI : ∀ f : Lp ℂ 2 (literalPinchingFullArea.restrict (U ×ˢ (univ : Set ℝ))),
      I f =ᵐ[literalPinchingFullArea] (U ×ˢ (univ : Set ℝ)).indicator f)
    (R : ActualPDE.L2Space G →L[ℂ] Lp ℂ 2 (literalPinchingBandArea A B))
    (hR : ∀ f : ActualPDE.L2Space G, R f =ᵐ[literalPinchingBandArea A B]
      fun x => f (OrbitSurface.projection G (p x)))
    (hRP : Measure.QuasiMeasurePreserving (OrbitSurface.projection G ∘ p)
      (literalPinchingBandArea A B) (ActualPDE.surfaceArea G))
    (K : ℂ → Lp ℂ 2 (literalPinchingBandArea A B) →L[ℂ] Lp ℂ 2 literalPinchingFullArea)
    (hKA : AnalyticOnNhd ℂ K (rightHalfPlane (1 / 2)))
    (hKR : ∀ z ∈ rightHalfPlane (1 / 2), ∀ f : Lp ℂ 2 (literalPinchingBandArea A B),
      K z f =ᵐ[literalPinchingFullArea] fun x =>
        ∫ y, literalPinchingCutoffKernel z ell A B C J (deriv κ) (deriv (deriv κ))
          (x,y) * f y ∂literalPinchingBandArea A B)
    (hOff : ∀ z, ∀ x y : ℝ × ℝ, x.1 ∉ U →
      literalPinchingCutoffKernel z ell A B C J (deriv κ) (deriv (deriv κ)) (x,y) = 0)
    (hDifferential : ∀ (u : ActualPDE.Surface G → ℂ), ActualPDE.IsSmoothSquareIntegrable G u →
      ActualPDE.IsSmoothSquareIntegrable H (fun x => (χ x : ℂ) * u (SubgroupLoops.inclusion H G hHG x)) →
      ∃ f : ℝ × ℝ → ℂ, ContDiff ℝ 1 f ∧
        (∀ᵐ x ∂literalPinchingBandArea A B, f x = u (OrbitSurface.projection G (p x))) ∧
        ∀ᵐ y ∂literalPinchingFullArea.restrict (U ×ˢ (univ : Set ℝ)),
          ActualPDE.positiveHyperbolicExpression H
            (fun x => (χ x : ℂ) * u (SubgroupLoops.inclusion H G hHG x)) (p y) -
              (χ (OrbitSurface.projection H (p y)) : ℂ) * ActualPDE.positiveHyperbolicExpression G u (p y) =
          -physicalRadialCutoffDifferential (fun a => (ell^2+a^2)*deriv κ a)
            (fun a => f (a,y.2)) y.1) :
    ∀ z ∈ rightHalfPlane (1 / 2), (I.comp E).toContinuousLinearMap.comp
      (M.comp ((partialResolvent (laplacian H gH) (z * (1 - z))).comp D)) =
      (K z).comp (R.comp (partialResolvent (laplacian G gG) (-1))) := by
  let μ := literalPinchingFullArea
  let W := U ×ˢ (univ : Set ℝ)
  let A₀ := laplacian G gG
  let B₀ := laplacian H gH
  let R₀ := partialResolvent A₀ (-1)
  let F := I.comp E
  let L (z : ℂ) := I.toContinuousLinearMap.adjoint.comp (K z)
  have hWm : MeasurableSet W := P.activeMeasurable.prod MeasurableSet.univ
  have hBand : Icc A B ×ˢ (univ : Set ℝ) ⊆ W :=
    prod_mono (fun _ ha => P.activeContainsPositive (hA.trans_le ha.1)) subset_rfl
  have hRR := partialResolvent_right A₀ (-1) hG₀
  have hRL := partialResolvent_left A₀ (-1) hG₀
  have hRef := cutoff_closed_domain_commutator_from_reference A₀ B₀ (-1) R₀ T D hRR hRL hDef
  have hOffχ (x : OrbitSurface H) (hx : x ∉ OrbitSurface.projection H '' V) : (χ x : ℂ) = 0 :=
    image_eq_zero_of_notMem_tsupport (f := fun q : OrbitSurface H => (χ q : ℂ))
      (fun hy => hx (hχ.supportInside hy))
  have hRaw := actual_reference_end_cutoff_raw_readout H G hHG V hV hSat hFibre
    (fun x => (χ x : ℂ)) hOffχ T hT
  have hKOff (z : ℂ) (hz : z ∈ rightHalfPlane (1 / 2))
      (f : Lp ℂ 2 (literalPinchingBandArea A B)) :
      ∀ᵐ x ∂μ, x ∉ W → K z f x = 0 := by
    filter_upwards [hKR z hz f] with x hx h
    have hxU : x.1 ∉ U := fun n => h ⟨n,mem_univ _⟩
    rw [hx]
    simp only [hOff z x _ hxU,zero_mul,integral_zero]
  have hIRec (z : ℂ) (hz : z ∈ rightHalfPlane (1 / 2)) (f : Lp ℂ 2 (literalPinchingBandArea A B)) :
      I (L z f) = K z f :=
    fixed_cell_zero_extension_adjoint_recover μ W hWm I hI (K z f) (hKOff z hz f)
  have hFRec (z : ℂ) (hz : z ∈ rightHalfPlane (1 / 2)) (f : Lp ℂ 2 (literalPinchingBandArea A B)) :
      F (F.toContinuousLinearMap.adjoint (K z f)) = K z f := by
    have hAdj : F.toContinuousLinearMap.adjoint = E.toContinuousLinearMap.adjoint.comp
        I.toContinuousLinearMap.adjoint := by
      rw [show F.toContinuousLinearMap = I.toContinuousLinearMap.comp E.toContinuousLinearMap from rfl,
        adjoint_comp]
    obtain ⟨v,hv⟩ := hESurj (L z f)
    rw [hAdj]
    change I (E (E.toContinuousLinearMap.adjoint (L z f))) = _
    rw [← hv]
    have hId := congrArg (fun Q : ActualPDE.L2Space H →L[ℂ] ActualPDE.L2Space H => Q v)
      E.adjoint_comp_self
    change E.toContinuousLinearMap.adjoint (E v) = v at hId
    rw [hId,hv]
    exact hIRec z hz f
  have hCore : (A₀.graph : Set (ActualPDE.L2Space G × ActualPDE.L2Space G)) =
      closure (compactCoreGraph G : Set (ActualPDE.L2Space G × ActualPDE.L2Space G)) := by
    rw [laplacian_graph G gG]
    rfl
  apply actual_cyclic_reference_factor_into_fixed_period H g hH gH A₀ (compactCoreGraph G) hCore
    R₀ M D R F K hKA hFRec hRR
  intro r hr b hb
  have hz : (r : ℂ) ∈ rightHalfPlane (1 / 2) := by change 1 / 2 < (r : ℂ).re; simpa using (by linarith : 1 / 2 < r)
  obtain ⟨S,hS⟩ := hW r hr
  have hL (f : Lp ℂ 2 (literalPinchingBandArea A B)) : L (r : ℂ) f =ᵐ[μ.restrict W]
      fun x => ∫ y, literalPinchingCutoffKernel (r : ℂ) ell A B C J (deriv κ)
        (deriv (deriv κ)) (x,y) * f y ∂literalPinchingBandArea A B :=
    (fixed_cell_zero_extension_adjoint_readout μ W hWm I hI (K (r : ℂ) f)).trans
      ((hKR (r : ℂ) hz f).filter_mono (ae_mono Measure.restrict_le_self))
  have hTest := actual_reference_end_initial_band_kernel H G hHG g hH gG gH
    (fun x => (χ x : ℂ)) hχ.smooth _ subset_rfl hχ.closedOriginalSupport T D hRaw hRef
    ell A B C he hA hAB hCA hOpening r hr W hWm hBand p P.periodMeasure
    κ J hκ hκK hκBand hJ S hS (hRead r hr) θ hθ M hMAdj hM hθCell E hESurj hE
    (L (r : ℂ)) hL R hR hRP hDifferential b hb
  change I (E (M (partialResolvent B₀ ((r : ℂ) * (1 - (r : ℂ)))
    (D (b.2 - (-1 : ℂ) • b.1))))) = K (r : ℂ) (R b.1)
  rw [hTest,hIRec (r : ℂ) hz]

end WP.V5.Spectral.SchulzeExact
