import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.ActualCyclicInitialKernelOperator
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.ActualReferenceDefectCoreReadout
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.ActualCyclicKernelReferenceContinuation

/-! The actual reference defect of each original compact graph test is
paired with the same compact physical band and the same full model kernel. -/

noncomputable section
set_option autoImplicit false

open Set Filter MeasureTheory InnerProductSpace
open scoped MatrixGroups UpperHalfPlane ContDiff

namespace WP.V5.Spectral.SchulzeExact

open WP.Geometry.HyperbolicModel WP.V5.Task2.CriticalMoving
open WP.V5.Task2.CriticalMoving.ActualOperator WP.V5.Task2.CriticalMoving.PartialSpectral
open WP.V5.Stage1.MarkedQuotientTransport WP.V5.Stage1.CriticalTrials

variable (H G : Subgroup SL(2, ℝ)) (hHG : H ≤ G)
  [DiscreteTopology H] [IsCancelSMul H ℍ] [DiscreteTopology G] [IsCancelSMul G ℍ]

/-- The actual cutoff operator uses exactly the same smooth representative
at each point inside its physical measured embedding. -/
theorem actual_reference_end_cutoff_raw_readout
    (V : Set ℍ) (hO : IsOpen V)
    (hSat : OrbitSurface.projection H ⁻¹' (OrbitSurface.projection H '' V) = V)
    (hFibre : ∀ x ∈ V, ∀ y ∈ V, OrbitSurface.projection G x = OrbitSurface.projection G y →
      OrbitSurface.projection H x = OrbitSurface.projection H y)
    (χ : ActualPDE.Surface H → ℂ) (hOff : ∀ x ∉ OrbitSurface.projection H '' V, χ x = 0)
    (T : ActualPDE.L2Space G →L[ℂ] ActualPDE.L2Space H)
    (hT : ∀ f : ActualPDE.L2Space G, T f =ᵐ[ActualPDE.surfaceArea H]
        fun x => χ x * f (SubgroupLoops.inclusion H G hHG x)) :
    ∀ (u : ActualPDE.Surface G → ℂ) (hu : MemLp u 2 (ActualPDE.surfaceArea G)),
      T (hu.toLp u) =ᵐ[ActualPDE.surfaceArea H]
        fun x => χ x * u (SubgroupLoops.inclusion H G hHG x) := by
  intro u hu
  let e := SubgroupLoops.inclusion H G hHG
  let B := OrbitSurface.projection H '' V
  let C := OrbitSurface.projection G '' V
  have hB : MeasurableSet B := ((OrbitSurface.isOpenQuotientMap_projection H).isOpenMap V hO).measurableSet
  have hE : MeasurePreserving e ((ActualPDE.surfaceArea H).restrict B)
      ((ActualPDE.surfaceArea G).restrict C) :=
    end_inclusion_measurePreserving H G hHG V hO hSat hFibre
  have hQ : Measure.QuasiMeasurePreserving e ((ActualPDE.surfaceArea H).restrict B)
      (ActualPDE.surfaceArea G) :=
    hE.quasiMeasurePreserving.mono_right Measure.restrict_le_self.absolutelyContinuous
  have hF := (ae_restrict_iff' hB).mp (hQ.ae hu.coeFn_toLp)
  filter_upwards [hT (hu.toLp u),hF] with x hx h
  rw [hx]
  by_cases hxB : x ∈ B
  · exact congrArg (fun q : ℂ => χ x * q) (h hxB)
  · rw [hOff x hxB,zero_mul,zero_mul]

set_option maxHeartbeats 2100000 in
-- Compact original graph representatives are tested on the same measured model.
/-- The true original reference defect and model resolvent equal the
physical band kernel on all compact tests of the actual graph. -/
theorem actual_reference_end_initial_band_kernel
    (g : SL(2, ℝ)) (hH : H = Subgroup.zpowers g)
    (gG : GraphSingleValued (closedDifferentialGraph G))
    (gH : GraphSingleValued (closedDifferentialGraph H))
    (χ : ActualPDE.Surface H → ℂ)
    (hχ : ContDiffOn ℝ ∞ (ActualPDE.zeroExtendedLift H χ) ActualPDE.upperHalfPlaneSet)
    (K : Set (ActualPDE.Surface H)) (hχK : tsupport χ ⊆ K)
    (hK : Topology.IsClosedEmbedding (fun x : K => SubgroupLoops.inclusion H G hHG x.val))
    (T D : ActualPDE.L2Space G →L[ℂ] ActualPDE.L2Space H)
    (hRaw : ∀ (u : ActualPDE.Surface G → ℂ) (hu : MemLp u 2 (ActualPDE.surfaceArea G)),
      T (hu.toLp u) =ᵐ[ActualPDE.surfaceArea H]
        fun x => χ x * u (SubgroupLoops.inclusion H G hHG x))
    (hT : let A := laplacian G gG
      let B := laplacian H gH
      ∀ w : A.domain, ∃ h : T (w : ActualPDE.L2Space G) ∈ B.domain,
        B ⟨T (w : ActualPDE.L2Space G),h⟩ =
          T (A w) + D (A w - (-1 : ℂ) • (w : ActualPDE.L2Space G)))
    (ell A A₁ B : ℝ) (he : 0 ≤ ell) (hA : 0 < A) (hAA : A ≤ A₁) (hBA : B < A)
    (hOpening : ell = 0 → B < A/2 ∧ B < 1) (r : ℝ) (hr : 1 < r)
    (U : Set (ℝ × ℝ)) (hU : MeasurableSet U)
    (hBandU : Icc A A₁ ×ˢ (univ : Set ℝ) ⊆ U)
    (p : ℝ × ℝ → ℍ)
    (hq : MeasurePreserving (OrbitSurface.projection H ∘ p)
      (literalPinchingFullArea.restrict U) (OrbitSurface.area H))
    (κ J : ℝ → ℝ) (hκ : ContDiff ℝ 2 κ) (hκK : HasCompactSupport (deriv κ))
    (hκBand : tsupport (deriv κ) ⊆ Icc A A₁) (hJ : ∀ b > B, J b = 0)
    (D₀ : ℝ → ℝ)
    (hW : ∀ b ≤ B, ∀ a ∈ Icc A A₁, ∀ t v : ℝ,
      ‖pinchingSeparatedGreenRow (r : ℂ) ell a b (t-v)‖ +
        ‖pinchingSeparatedNormalRow (r : ℂ) ell a b (t-v)‖ ≤ D₀ b)
    (hRead : ∀ᵐ x ∂literalPinchingFullArea.restrict U, x.1 ≤ B →
      ∀ᵐ y ∂literalPinchingFullArea.restrict U, y.1 ∈ Icc A A₁ →
        orbitHyperbolicGreenKernel H (r : ℂ) (OrbitSurface.projection H (p x))
          (OrbitSurface.projection H (p y)) = pinchingSeparatedGreenRow (r : ℂ) ell y.1 x.1 (y.2-x.2))
    (J₀ : ActualPDE.Surface H → ℝ) (hJ₀ : Continuous J₀)
    (W : ActualPDE.L2Space H →L[ℂ] ActualPDE.L2Space H) (hWAdj : W.adjoint = W)
    (hWRead : ∀ v : ActualPDE.L2Space H, W v =ᵐ[ActualPDE.surfaceArea H]
      fun x => (J₀ x : ℂ) * v x)
    (hJCell : ∀ᵐ x ∂literalPinchingFullArea.restrict U, J₀ (OrbitSurface.projection H (p x)) = J x.1)
    (E : ActualPDE.L2Space H →ₗᵢ[ℂ] Lp ℂ 2 (literalPinchingFullArea.restrict U))
    (hESurj : Function.Surjective E)
    (hERead : ∀ f : ActualPDE.L2Space H, E f =ᵐ[literalPinchingFullArea.restrict U]
      fun x => f (OrbitSurface.projection H (p x)))
    (K₀ : Lp ℂ 2 (literalPinchingBandArea A A₁) →L[ℂ] Lp ℂ 2 (literalPinchingFullArea.restrict U))
    (hKRead : ∀ f : Lp ℂ 2 (literalPinchingBandArea A A₁), K₀ f =ᵐ[literalPinchingFullArea.restrict U]
      fun x => ∫ y, literalPinchingCutoffKernel (r : ℂ) ell A A₁ B J (deriv κ) (deriv (deriv κ))
        (x,y) * f y ∂literalPinchingBandArea A A₁)
    (V : ActualPDE.L2Space G →L[ℂ] Lp ℂ 2 (literalPinchingBandArea A A₁))
    (hV : ∀ f : ActualPDE.L2Space G, V f =ᵐ[literalPinchingBandArea A A₁]
      fun x => f (OrbitSurface.projection G (p x)))
    (hVP : Measure.QuasiMeasurePreserving (OrbitSurface.projection G ∘ p)
      (literalPinchingBandArea A A₁) (ActualPDE.surfaceArea G))
    (hDifferential : ∀ (u : ActualPDE.Surface G → ℂ), ActualPDE.IsSmoothSquareIntegrable G u →
      ActualPDE.IsSmoothSquareIntegrable H (fun x => χ x * u (SubgroupLoops.inclusion H G hHG x)) →
      ∃ f : ℝ × ℝ → ℂ, ContDiff ℝ 1 f ∧
        (∀ᵐ x ∂literalPinchingBandArea A A₁, f x = u (OrbitSurface.projection G (p x))) ∧
        ∀ᵐ y ∂literalPinchingFullArea.restrict U,
          ActualPDE.positiveHyperbolicExpression H
            (fun x => χ x * u (SubgroupLoops.inclusion H G hHG x)) (p y) -
              χ (OrbitSurface.projection H (p y)) * ActualPDE.positiveHyperbolicExpression G u (p y) =
          -physicalRadialCutoffDifferential (fun a => (ell^2+a^2)*deriv κ a)
            (fun a => f (a,y.2)) y.1) :
    ∀ b ∈ compactCoreGraph G,
      E (W (partialResolvent (laplacian H gH) ((r : ℂ)*(1-(r : ℂ)))
        (D (b.2 - (-1 : ℂ) • b.1)))) = K₀ (V b.1) := by
  intro b hb
  obtain ⟨u,v,hu,huc,huLp,hΔ,hf,d,hd,hdC,hdK,hdLp,hdRead⟩ :=
    actual_reference_defect_compact_model_readout H G hHG gG gH χ hχ K hχK hK T D hRaw hT b hb
  obtain ⟨f,hfC,hBand,hLocal⟩ := hDifferential u hu hf
  have hGraph : ∀ᵐ y ∂literalPinchingFullArea.restrict U,
      d (OrbitSurface.projection H (p y)) =
        -physicalRadialCutoffDifferential (fun a => (ell^2+a^2)*deriv κ a)
          (fun a => f (a,y.2)) y.1 := by
    filter_upwards [hLocal] with y hy
    rw [hdRead,← hΔ]
    exact hy
  have hVInitial : V b.1 =ᵐ[literalPinchingBandArea A A₁] f := by
    rw [huLp]
    filter_upwards [hV (hu.2.toLp u),hVP.ae hu.2.coeFn_toLp,hBand] with x hx₁ hx₂ hx₃
    exact hx₁.trans (hx₂.trans hx₃.symm)
  obtain ⟨M,hM⟩ := (hdK.image hdC.norm).bddAbove
  have hdBound (x : ActualPDE.Surface H) : ‖d x‖ ≤ max 0 M := by
    by_cases hx : x ∈ tsupport d
    · exact (hM ⟨x,hx,rfl⟩).trans (le_max_right _ _)
    · rw [image_eq_zero_of_notMem_tsupport hx,norm_zero]
      exact le_max_left _ _
  rw [hdLp]
  exact actual_cyclic_initial_graph_kernel_operator H g hH gH ell A A₁ B he hA hAA hBA hOpening r hr
    U hU hBandU (OrbitSurface.projection H ∘ p) hq f hfC κ J hκ hκK hκBand hJ
    d hdC hdK hd (max 0 M) hdBound D₀ hW hGraph hRead J₀ hJ₀ W hWAdj hWRead hJCell
    E hESurj hERead K₀ hKRead (V b.1) hVInitial

end WP.V5.Spectral.SchulzeExact
