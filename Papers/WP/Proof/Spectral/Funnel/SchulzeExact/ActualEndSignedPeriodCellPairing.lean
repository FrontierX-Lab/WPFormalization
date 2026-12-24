import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.ActualNestedEndIndicatorKernel
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.ActualFixedPeriodEmbedding
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.PhysicalNormalizedCellKernel

/-! Every compact physical cell reads the exact signed original end
difference, including its true unchanged cyclic model observation. -/

noncomputable section
set_option autoImplicit false

open Set Filter MeasureTheory InnerProductSpace ContinuousLinearMap
open scoped MatrixGroups UpperHalfPlane NNReal ENNReal ComplexConjugate

namespace WP.V5.Spectral.SchulzeExact

open WP.Geometry.HyperbolicModel WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.ActualOperator
open WP.V5.Task2.CriticalMoving.PartialSpectral

local instance (s : ℝ≥0) : DiscreteTopology (sourceGroup s) := literalNormalSourceFamily.discrete s
local instance (s : ℝ≥0) : IsCancelSMul (sourceGroup s) ℍ := literalNormalSourceFamily.free s

set_option maxHeartbeats 2450000 in
-- Include the same original compact signed difference through the actual model and its measured period.
/-- The signed comparison of the original nested resolution and its
cyclic model has the exact local normalized fixed-period cell integral. -/
theorem actual_end_signed_period_cell_pairing
    {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) (U : Set X) (hU : MeasurableSet U)
    (s : ℝ≥0) (H : Subgroup SL(2, ℝ)) [DiscreteTopology H] [IsCancelSMul H ℍ]
    (g : SL(2, ℝ)) (hH : H = Subgroup.zpowers g)
    (hHG : H ≤ sourceGroup s) (hGH : GraphSingleValued (closedDifferentialGraph H))
    (V : Set ℍ) (hV : IsOpen V)
    (hSat : OrbitSurface.projection H ⁻¹' (OrbitSurface.projection H '' V) = V)
    (hFibre : ∀ x ∈ V, ∀ y ∈ V, OrbitSurface.projection (sourceGroup s) x =
      OrbitSurface.projection (sourceGroup s) y → OrbitSurface.projection H x = OrbitSurface.projection H y)
    (θ χ κ : OrbitSurface H → ℝ) (hθ : Continuous θ) (hθB : ∀ x, |θ x| ≤ 1)
    (hOff : ∀ x ∉ OrbitSurface.projection H '' V, θ x = 0)
    (hχ : ∀ x, θ x * χ x = θ x) (hκ : ∀ x, θ x * κ x = θ x)
    (T N : normalSourceHilbert literalNormalSourceFamily s →L[ℂ] ActualPDE.L2Space H)
    (hT : ∀ f : normalSourceHilbert literalNormalSourceFamily s, T f =ᵐ[OrbitSurface.area H]
      fun x => (χ x : ℂ) * f (SubgroupLoops.inclusion H (sourceGroup s) hHG x))
    (hN : ∀ f : normalSourceHilbert literalNormalSourceFamily s, N f =ᵐ[OrbitSurface.area H]
      fun x => (κ x : ℂ) * f (SubgroupLoops.inclusion H (sourceGroup s) hHG x))
    (J : ActualPDE.L2Space H →L[ℂ] ActualPDE.L2Space H) (hJAdj : J.adjoint = J)
    (hJ : ∀ f : ActualPDE.L2Space H, J f =ᵐ[OrbitSurface.area H] fun x => (θ x : ℂ) * f x)
    (p : X → OrbitSurface H) (hp : MeasurePreserving p (μ.restrict U) (OrbitSurface.area H))
    (E : ActualPDE.L2Space H →L[ℂ] Lp ℂ 2 μ)
    (hE : ∀ f : ActualPDE.L2Space H, E f =ᵐ[μ] U.indicator (f ∘ p))
    (D : Set X) (hD : IsCompact D) (hpC : ContinuousOn p D)
    (O : Set X) (hO : MeasurableSet O) (hOU : O ⊆ U) (hOD : O ⊆ D)
    (hμO : μ O ≠ ∞) (hO₀ : 0 < μ O) (r w : ℝ) (hr : 1 < r) (hw : 1 < w) :
    let e := SubgroupLoops.inclusion H (sourceGroup s) hHG
    let R := partialResolvent (normalSourceOperator literalNormalSourceFamily s)
        ((r : ℂ) * (1 - (r : ℂ))) -
      partialResolvent (normalSourceOperator literalNormalSourceFamily s) ((w : ℂ) * (1 - (w : ℂ)))
    let S := partialResolvent (laplacian H hGH) ((r : ℂ) * (1 - (r : ℂ))) -
      partialResolvent (laplacian H hGH) ((w : ℂ) * (1 - (w : ℂ)))
    let M := J.comp (T.comp (R.comp (N.adjoint.comp J))) - J.comp (S.comp J)
    let P := originalInitialGreenDifferenceProfile r w (freeGreenAbelHolomorphicDiagonal (w : ℂ) (r : ℂ))
    let K := orbitRegularizedGreenDifferenceKernel (sourceGroup s) P
    let L := orbitRegularizedGreenDifferenceKernel H P
    let F (x y : OrbitSurface H) := (θ x : ℂ) * (K (e x) (e y) - L x y) * (θ y : ℂ)
    let u := physicalNormalizedCell μ hO hμO
    inner ℂ u (E (M (E.adjoint u))) = (μ.real O)⁻¹ •
      (∫ x in O, ∫ y in O, F (p x) (p y) ∂μ ∂μ) := by
  dsimp only
  let Γ := sourceGroup s
  let e := SubgroupLoops.inclusion H Γ hHG
  let ν := OrbitSurface.area H
  let R := partialResolvent (normalSourceOperator literalNormalSourceFamily s)
        ((r : ℂ) * (1 - (r : ℂ))) -
    partialResolvent (normalSourceOperator literalNormalSourceFamily s) ((w : ℂ) * (1 - (w : ℂ)))
  let S := partialResolvent (laplacian H hGH) ((r : ℂ) * (1 - (r : ℂ))) -
    partialResolvent (laplacian H hGH) ((w : ℂ) * (1 - (w : ℂ)))
  let M := J.comp (T.comp (R.comp (N.adjoint.comp J))) - J.comp (S.comp J)
  let P := originalInitialGreenDifferenceProfile r w (freeGreenAbelHolomorphicDiagonal (w : ℂ) (r : ℂ))
  let K := orbitRegularizedGreenDifferenceKernel Γ P
  let L := orbitRegularizedGreenDifferenceKernel H P
  let F (x y : OrbitSurface H) := (θ x : ℂ) * (K (e x) (e y) - L x y) * (θ y : ℂ)
  have hK : Continuous (Function.uncurry K) :=
    continuous_actual_abel_green_kernel_of_original_group Γ r w hr hw
  have hL : Continuous (Function.uncurry L) :=
    continuous_actual_abel_green_kernel_of_original_group H r w hr hw
  have hF (x : OrbitSurface H) : Continuous (F x) := by
    have hInner : Continuous (fun y => K (e x) (e y) - L x y) :=
      (hK.comp ((show Continuous (fun _ : OrbitSurface H => e x) from continuous_const).prodMk e.continuous)).sub
        (hL.comp ((show Continuous (fun _ : OrbitSurface H => x) from continuous_const).prodMk continuous_id))
    exact (hInner.const_mul _).mul (Complex.continuous_ofReal.comp hθ)
  obtain ⟨ψ,hψ₁,_,hψK,hψB⟩ := exists_continuous_one_zero_of_isCompact (hD.image_of_continuousOn hpC)
    isClosed_empty (disjoint_empty (p '' D))
  obtain ⟨W,hWAdj,_,hW⟩ := exists_actual_real_surface_multiplier H ψ ψ.continuous.measurable
    (fun x => by rw [abs_of_nonneg (hψB x).1]; exact (hψB x).2)
  let B := W.comp J
  have hB : ∀ f : ActualPDE.L2Space H, B f =ᵐ[ν]
      fun x => ((ψ x * θ x : ℝ) : ℂ) * f x := by
    intro f
    filter_upwards [hW (J f),hJ f] with x hx hy
    change W (J f) x = _
    rw [hx,hy,Complex.ofReal_mul,mul_assoc]
  have hBAdj : B.adjoint = J.comp W := by
    change (W.comp J).adjoint = _
    rw [adjoint_comp,hJAdj,hWAdj]
  have hQ : ∀ f : ActualPDE.L2Space H, W (M (W f)) =ᵐ[ν] fun x =>
      ∫ y, (ψ x : ℂ) * F x y * (ψ y : ℂ) * f y ∂ν := by
    intro f
    have hObs := actual_nested_end_compact_signed_kernel s H g hH hHG hGH V hV hSat hFibre θ χ κ
      hθ.measurable hθB hOff hχ hκ T N hT hN ψ (tsupport ψ) hψK
      (fun x hx => image_eq_zero_of_notMem_tsupport hx) ψ.continuous.measurable
      (fun x => by rw [abs_of_nonneg (hψB x).1]; exact (hψB x).2) B hB r w hr hw f
    rw [hBAdj] at hObs
    have hObs' : W (M (W f)) =ᵐ[ν] fun x => ∫ y,
        ((ψ x * θ x : ℝ) : ℂ) * (K (e x) (e y) - L x y) * ((ψ y * θ y : ℝ) : ℂ) * f y ∂ν := by
      simpa only [M,R,S,sub_apply,map_sub,B,comp_apply] using hObs
    refine hObs'.trans (Eventually.of_forall fun x => integral_congr_ae
      (Eventually.of_forall fun y => ?_))
    simp only [Complex.ofReal_mul,F,e,K,L,P,Γ]
    ring
  have hRow (x : OrbitSurface H) : MemLp (fun y => conj ((ψ x : ℂ) * F x y * (ψ y : ℂ))) 2 ν := by
    have hC : Continuous (fun y => conj ((ψ x : ℂ) * F x y * (ψ y : ℂ))) :=
      Complex.continuous_conj.comp (((hF x).const_mul _).mul
        (Complex.continuous_ofReal.comp ψ.continuous))
    have hs : tsupport (fun y => conj ((ψ x : ℂ) * F x y * (ψ y : ℂ))) ⊆ tsupport ψ := by
      apply closure_minimal _ (isClosed_tsupport ψ)
      intro y hy
      by_contra h
      exact hy (by simp only [image_eq_zero_of_notMem_tsupport h,Complex.ofReal_zero,mul_zero,map_zero])
    exact hC.memLp_of_hasCompactSupport (hψK.of_isClosed_subset (isClosed_tsupport _) hs)
  obtain ⟨C,hCA,hCR⟩ := exists_measured_indicator_projection μ O hO
  have hRead := actual_fixed_period_compact_kernel_transport μ ν U O hU hO hOU p hp E hE C hCA hCR
    M W hWAdj ψ hW (fun x hx => hψ₁ ⟨x,hOD hx,rfl⟩) F hRow hQ
  exact physical_normalized_cell_kernel_pairing μ O hO hμO hO₀ C (E.comp (M.comp E.adjoint))
    hCA hCR (fun x y => F (p x) (p y)) hRead

end WP.V5.Spectral.SchulzeExact
