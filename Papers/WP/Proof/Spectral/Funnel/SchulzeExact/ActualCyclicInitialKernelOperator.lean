import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.ActualCyclicGraphKernelPair
import Papers.WP.Proof.Spectral.CriticalMatching.Trials.CompactCoreDensity
import Papers.WP.Proof.Spectral.CriticalMatching.Trials.CompactCoreRepresentatives

/-! The exact physical compact-graph pairing determines the original
initial cyclic kernel operator on the whole measured period. -/

noncomputable section
set_option autoImplicit false

open Set Filter MeasureTheory InnerProductSpace
open scoped MatrixGroups UpperHalfPlane

namespace WP.V5.Spectral.SchulzeExact

open WP.Geometry.HyperbolicModel WP.V5.Task2.CriticalMoving
open WP.V5.Stage1.CriticalTrials WP.V5.Stage1.MarkedQuotientTransport WP.V5.Stage1.FermiCollar
open WP.V5.Task2.CriticalMoving.ActualOperator WP.V5.Task2.CriticalMoving.PartialSpectral

set_option maxHeartbeats 1400000 in
/-- Original smooth compact testing and the true measured period
give an equality of Hilbert-space vectors for the physical band
kernel, for each actual original compact graph defect. -/
theorem actual_cyclic_initial_graph_kernel_operator
    (H : Subgroup SL(2,ℝ)) [DiscreteTopology H] [IsCancelSMul H ℍ]
    (g : SL(2,ℝ)) (hH : H = Subgroup.zpowers g)
    (hG : GraphSingleValued (closedDifferentialGraph H))
    (ell A A₁ B : ℝ) (he : 0 ≤ ell) (hA : 0 < A) (hAA : A ≤ A₁) (hBA : B < A)
    (hOpening : ell = 0 → B < A/2 ∧ B < 1) (r : ℝ) (hr : 1 < r)
    (U : Set (ℝ × ℝ)) (hU : MeasurableSet U)
    (hBandU : Icc A A₁ ×ˢ (univ : Set ℝ) ⊆ U)
    (q : ℝ × ℝ → OrbitSurface H)
    (hq : MeasurePreserving q (literalPinchingFullArea.restrict U) (OrbitSurface.area H))
    (u : ℝ × ℝ → ℂ) (hu : ContDiff ℝ 1 u)
    (κ J : ℝ → ℝ) (hκ : ContDiff ℝ 2 κ) (hκK : HasCompactSupport (deriv κ))
    (hκBand : tsupport (deriv κ) ⊆ Icc A A₁) (hJ : ∀ b > B, J b = 0)
    (d : ActualPDE.Surface H → ℂ) (hd : Continuous d) (hdK : HasCompactSupport d)
    (hdL : MemLp d 2 (ActualPDE.surfaceArea H)) (M : ℝ) (hM : ∀ x, ‖d x‖ ≤ M)
    (D₀ : ℝ → ℝ)
    (hW : ∀ b ≤ B, ∀ a ∈ Icc A A₁, ∀ t v : ℝ,
      ‖pinchingSeparatedGreenRow (r : ℂ) ell a b (t-v)‖ +
        ‖pinchingSeparatedNormalRow (r : ℂ) ell a b (t-v)‖ ≤ D₀ b)
    (hGraph : ∀ᵐ y ∂literalPinchingFullArea.restrict U,
      d (q y) = -physicalRadialCutoffDifferential (fun a => (ell^2+a^2)*deriv κ a)
        (fun a => u (a,y.2)) y.1)
    (hRead : ∀ᵐ x ∂literalPinchingFullArea.restrict U, x.1 ≤ B →
      ∀ᵐ y ∂literalPinchingFullArea.restrict U, y.1 ∈ Icc A A₁ →
        orbitHyperbolicGreenKernel H (r : ℂ) (q x) (q y) =
          pinchingSeparatedGreenRow (r : ℂ) ell y.1 x.1 (y.2-x.2))
    (J₀ : ActualPDE.Surface H → ℝ) (hJ₀ : Continuous J₀)
    (W : ActualPDE.L2Space H →L[ℂ] ActualPDE.L2Space H) (hWAdj : W.adjoint = W)
    (hWRead : ∀ v : ActualPDE.L2Space H, W v =ᵐ[ActualPDE.surfaceArea H]
      fun x => (J₀ x : ℂ) * v x)
    (hJCell : ∀ᵐ x ∂literalPinchingFullArea.restrict U, J₀ (q x) = J x.1)
    (E : ActualPDE.L2Space H →ₗᵢ[ℂ] Lp ℂ 2 (literalPinchingFullArea.restrict U))
    (hESurj : Function.Surjective E)
    (hERead : ∀ f : ActualPDE.L2Space H, E f =ᵐ[literalPinchingFullArea.restrict U] f ∘ q)
    (K : Lp ℂ 2 (literalPinchingBandArea A A₁) →L[ℂ] Lp ℂ 2 (literalPinchingFullArea.restrict U))
    (hKRead : ∀ f : Lp ℂ 2 (literalPinchingBandArea A A₁), K f =ᵐ[literalPinchingFullArea.restrict U]
      fun x => ∫ y, literalPinchingCutoffKernel (r : ℂ) ell A A₁ B J (deriv κ) (deriv (deriv κ))
        (x,y) * f y ∂literalPinchingBandArea A A₁)
    (f : Lp ℂ 2 (literalPinchingBandArea A A₁))
    (hF : f =ᵐ[literalPinchingBandArea A A₁] u) :
    E (W (partialResolvent (laplacian H hG) ((r : ℂ)*(1-(r : ℂ))) (hdL.toLp d))) = K f := by
  let μ := literalPinchingFullArea.restrict U
  let R := partialResolvent (laplacian H hG) ((r : ℂ)*(1-(r : ℂ))) (hdL.toLp d)
  let C := (compactCoreGraph H).map (LinearMap.fst ℂ (ActualPDE.L2Space H) (ActualPDE.L2Space H))
  have hDense : Dense (C : Set (ActualPDE.L2Space H)) := compactCoreGraph_dense_proved H
  let F (v : ActualPDE.L2Space H) := inner ℂ (E v) (E (W R))
  let G (v : ActualPDE.L2Space H) := inner ℂ (E v) (K f)
  have hFCont : Continuous F := E.continuous.inner continuous_const
  have hGCont : Continuous G := E.continuous.inner continuous_const
  have hEq : EqOn F G C := by
    intro v hv
    obtain ⟨p,hp,hpv⟩ := hv
    obtain ⟨w,w',hw,hw',hwK,_,hw₁,_⟩ := (compactCoreGraph_mem_iff H p).mp hp
    have hvw : v = hw.2.toLp w := hpv.symm.trans hw₁.symm
    let t (x : ActualPDE.Surface H) : ℂ := (J₀ x : ℂ) * w x
    have hWC : Continuous w := actual_complex_surface_continuous H w (hw.1.of_le (by simp))
    have ht : Continuous t := (Complex.continuous_ofReal.comp hJ₀).mul hWC
    have htK : HasCompactSupport t := by
      apply hwK.mono'
      intro x hx
      by_contra hz
      exact hx (by simp only [t,image_eq_zero_of_notMem_tsupport hz,mul_zero])
    have htL : MemLp t 2 (ActualPDE.surfaceArea H) := ht.memLp_of_hasCompactSupport htK
    have hWt : W v = htL.toLp t := by
      apply Lp.ext
      rw [hvw]
      filter_upwards [hWRead (hw.2.toLp w),hw.2.coeFn_toLp,htL.coeFn_toLp] with x h₀ h₁ h₂
      rw [h₀,h₁,h₂]
    have htRead : ∀ᵐ x ∂μ, t (q x) = (J x.1 : ℂ) * w (q x) :=
      hJCell.mono (fun x hx => by simp only [t,hx])
    have hPair := actual_cyclic_graph_kernel_pair H g hH hG ell A A₁ B
      he hA hAA hBA hOpening r hr U hU hBandU q hq u hu κ J hκ hκK hκBand hJ
      d t hd ht hdK htK hdL htL M hM D₀ hW hGraph hRead w hWC htRead
    change inner ℂ (E v) (E (W R)) = inner ℂ (E v) (K f)
    calc
      _ = inner ℂ (W v) R := by rw [E.inner_map_map,← W.adjoint_inner_right,hWAdj]
      _ = _ := by
        rw [hWt,hPair,MeasureTheory.L2.inner_def]
        apply integral_congr_ae
        have hw' := hq.quasiMeasurePreserving.ae hw.2.coeFn_toLp
        filter_upwards [hERead v,hw',hKRead f] with x h₀ h₁ h₂
        have h₃ : v (q x) = w (q x) := by rw [hvw]; exact h₁
        rw [h₀,h₂,Function.comp_apply,h₃]
        apply congrArg (inner ℂ (w (q x)))
        apply integral_congr_ae
        filter_upwards [hF] with y hy
        rw [hy]
  have hAll := Continuous.ext_on hDense hFCont hGCont hEq
  apply ext_inner_left ℂ
  intro v
  obtain ⟨w,rfl⟩ := hESurj v
  exact congrFun hAll w

end WP.V5.Spectral.SchulzeExact
