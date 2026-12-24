import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.ActualNormalReducedData
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.ActualCyclicCompactGreenReadout
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.ActualReferenceEndOperators
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.WeightedMeasuredEndKernel
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.NormalGreenNegativeMatrix
import Mathlib.Topology.UrysohnsLemma

/-! Compact measurable tests in the genuine end see the signed
difference of the actual original and cyclic Green kernels. -/

noncomputable section
set_option autoImplicit false

open Set Filter MeasureTheory InnerProductSpace ContinuousLinearMap
open scoped MatrixGroups UpperHalfPlane NNReal ComplexConjugate

namespace WP.V5.Spectral.SchulzeExact

open WP.Geometry.HyperbolicModel WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.ActualOperator
open WP.V5.Task2.CriticalMoving.PartialSpectral

local instance (s : ℝ≥0) : DiscreteTopology (sourceGroup s) := literalNormalSourceFamily.discrete s
local instance (s : ℝ≥0) : IsCancelSMul (sourceGroup s) ℍ := literalNormalSourceFamily.free s

private theorem compact_weighted_continuous_kernel_row_memLp
    {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) [IsFiniteMeasureOnCompacts μ]
    (ψ : C(X,ℝ)) (hψ : HasCompactSupport ψ) (K : X → X → ℂ)
    (hK : Continuous (Function.uncurry K)) (x : X) :
    MemLp (fun y => conj ((ψ x : ℂ) * K x y * (ψ y : ℂ))) 2 μ := by
  have hC : Continuous (fun y => conj ((ψ x : ℂ) * K x y * (ψ y : ℂ))) :=
    Complex.continuous_conj.comp
      (((hK.comp (continuous_const.prodMk continuous_id)).const_mul (ψ x : ℂ)).mul
        (Complex.continuous_ofReal.comp ψ.continuous))
  have hSupp : tsupport (fun y => conj ((ψ x : ℂ) * K x y * (ψ y : ℂ))) ⊆ tsupport ψ := by
    apply closure_minimal _ (isClosed_tsupport ψ)
    intro y hy
    by_contra h
    exact hy (by simp only [image_eq_zero_of_notMem_tsupport h,Complex.ofReal_zero,mul_zero,map_zero])
  exact hC.memLp_of_hasCompactSupport (hψ.of_isClosed_subset (isClosed_tsupport _) hSupp)

set_option maxHeartbeats 2700000 in
-- Genuine quotient measures and the two dense original Green comparisons are paired together.
/-- The compact compression of the signed original nested end operator
has its exact continuous Green kernel on all local measurable tests. -/
theorem actual_nested_end_compact_signed_kernel
    (s : ℝ≥0) (H : Subgroup SL(2, ℝ)) [DiscreteTopology H] [IsCancelSMul H ℍ]
    (g : SL(2, ℝ)) (hH : H = Subgroup.zpowers g)
    (hHG : H ≤ sourceGroup s) (hGH : GraphSingleValued (closedDifferentialGraph H))
    (V : Set ℍ) (hV : IsOpen V)
    (hSat : OrbitSurface.projection H ⁻¹' (OrbitSurface.projection H '' V) = V)
    (hFibre : ∀ x ∈ V, ∀ y ∈ V, OrbitSurface.projection (sourceGroup s) x =
      OrbitSurface.projection (sourceGroup s) y → OrbitSurface.projection H x = OrbitSurface.projection H y)
    (θ χ κ : OrbitSurface H → ℝ) (hθm : Measurable θ) (hθB : ∀ x, |θ x| ≤ 1)
    (hOff : ∀ x ∉ OrbitSurface.projection H '' V, θ x = 0)
    (hχ : ∀ x, θ x * χ x = θ x) (hκ : ∀ x, θ x * κ x = θ x)
    (T U : normalSourceHilbert literalNormalSourceFamily s →L[ℂ] ActualPDE.L2Space H)
    (hT : ∀ f : normalSourceHilbert literalNormalSourceFamily s, T f =ᵐ[OrbitSurface.area H]
      fun x => (χ x : ℂ) * f (SubgroupLoops.inclusion H (sourceGroup s) hHG x))
    (hU : ∀ f : normalSourceHilbert literalNormalSourceFamily s, U f =ᵐ[OrbitSurface.area H]
      fun x => (κ x : ℂ) * f (SubgroupLoops.inclusion H (sourceGroup s) hHG x))
    (τ : OrbitSurface H → ℝ) (C : Set (OrbitSurface H)) (hC : IsCompact C)
    (hτ : ∀ x ∉ C, τ x = 0) (hτm : Measurable τ) (hτB : ∀ x, |τ x| ≤ 1)
    (J : ActualPDE.L2Space H →L[ℂ] ActualPDE.L2Space H)
    (hJ : ∀ f : ActualPDE.L2Space H, J f =ᵐ[OrbitSurface.area H]
      fun x => ((τ x * θ x : ℝ) : ℂ) * f x)
    (r w : ℝ) (hr : 1 < r) (hw : 1 < w) :
    let e := SubgroupLoops.inclusion H (sourceGroup s) hHG
    let R := partialResolvent (normalSourceOperator literalNormalSourceFamily s)
        ((r : ℂ) * (1 - (r : ℂ))) -
      partialResolvent (normalSourceOperator literalNormalSourceFamily s) ((w : ℂ) * (1 - (w : ℂ)))
    let S := partialResolvent (laplacian H hGH) ((r : ℂ) * (1 - (r : ℂ))) -
      partialResolvent (laplacian H hGH) ((w : ℂ) * (1 - (w : ℂ)))
    let P := originalInitialGreenDifferenceProfile r w (freeGreenAbelHolomorphicDiagonal (w : ℂ) (r : ℂ))
    let K := orbitRegularizedGreenDifferenceKernel (sourceGroup s) P
    let L := orbitRegularizedGreenDifferenceKernel H P
    let F (x y : OrbitSurface H) :=
      ((τ x * θ x : ℝ) : ℂ) * (K (e x) (e y) - L x y) * ((τ y * θ y : ℝ) : ℂ)
    ∀ f : ActualPDE.L2Space H,
      J (T (R (U.adjoint (J.adjoint f)))) - J (S (J.adjoint f)) =ᵐ[OrbitSurface.area H]
        fun x => ∫ y, F x y * f y ∂OrbitSurface.area H := by
  dsimp only
  let G := sourceGroup s
  let e := SubgroupLoops.inclusion H G hHG
  let μ := OrbitSurface.area H
  let ν := OrbitSurface.area G
  let R := partialResolvent (normalSourceOperator literalNormalSourceFamily s)
      ((r : ℂ) * (1 - (r : ℂ))) -
    partialResolvent (normalSourceOperator literalNormalSourceFamily s) ((w : ℂ) * (1 - (w : ℂ)))
  let S := partialResolvent (laplacian H hGH) ((r : ℂ) * (1 - (r : ℂ))) -
    partialResolvent (laplacian H hGH) ((w : ℂ) * (1 - (w : ℂ)))
  let c := freeGreenAbelHolomorphicDiagonal (w : ℂ) (r : ℂ)
  let P := originalInitialGreenDifferenceProfile r w c
  let K := orbitRegularizedGreenDifferenceKernel G P
  let L := orbitRegularizedGreenDifferenceKernel H P
  let B := OrbitSurface.projection H '' V
  let B' := OrbitSurface.projection G '' V
  let θ₀ (x : OrbitSurface H) := τ x * θ x
  let K₀ (x y : OrbitSurface H) : ℂ := (θ₀ x : ℂ) * K (e x) (e y) * (θ₀ y : ℂ)
  let L₀ (x y : OrbitSurface H) : ℂ := (θ₀ x : ℂ) * L x y * (θ₀ y : ℂ)
  let O := J.comp T
  let O' := J.comp U
  have hO : ∀ f : normalSourceHilbert literalNormalSourceFamily s,
      O f =ᵐ[μ] fun x => (θ₀ x : ℂ) * f (e x) := by
    intro f
    filter_upwards [hJ (T f),hT f] with x hx hy
    change J (T f) x = _
    rw [hx,hy,← mul_assoc,← Complex.ofReal_mul]
    simp only [θ₀,mul_assoc,hχ,e,G]
  have hO' : ∀ f : normalSourceHilbert literalNormalSourceFamily s,
      O' f =ᵐ[μ] fun x => (θ₀ x : ℂ) * f (e x) := by
    intro f
    filter_upwards [hJ (U f),hU f] with x hx hy
    change J (U f) x = _
    rw [hx,hy,← mul_assoc,← Complex.ofReal_mul]
    simp only [θ₀,mul_assoc,hκ,e,G]
  have hOO : O' = O := by
    apply ContinuousLinearMap.ext
    intro f
    exact Lp.ext ((hO' f).trans (hO f).symm)
  have hB : MeasurableSet B := ((OrbitSurface.isOpenQuotientMap_projection H).isOpenMap V hV).measurableSet
  have hE : MeasurePreserving e (μ.restrict B) (ν.restrict B') :=
    end_inclusion_measurePreserving H G hHG V hV hSat hFibre
  have hθOff (x : OrbitSurface H) (hx : x ∉ B) : θ₀ x = 0 := by simp only [θ₀,hOff x hx,mul_zero]
  have hθC (x : OrbitSurface H) (hx : θ₀ x ≠ 0) : x ∈ C := by
    by_contra h
    exact hx (by simp only [θ₀,hτ x h,zero_mul])
  have hK : Continuous (Function.uncurry K) := continuous_actual_abel_green_kernel_of_original_group G r w hr hw
  have hL : Continuous (Function.uncurry L) := continuous_actual_abel_green_kernel_of_original_group H r w hr hw
  obtain ⟨ψ,hψ₁,_,hψK,hψB⟩ := exists_continuous_one_zero_of_isCompact (hC.image e.continuous)
    isClosed_empty (disjoint_empty (e '' C))
  obtain ⟨W,hWAdj,_,hW⟩ := exists_actual_real_surface_multiplier G ψ ψ.continuous.measurable
    (fun x => by rw [abs_of_nonneg (hψB x).1]; exact (hψB x).2)
  have hA : ∀ f : normalSourceHilbert literalNormalSourceFamily s, W (R (W f)) =ᵐ[ν]
      fun x => ∫ y, (ψ x : ℂ) * K x y * (ψ y : ℂ) * f y ∂ν := by
    have h := actual_compact_weight_green_operator s r w hr hw c P rfl hK ψ ψ.continuous hψK W hWAdj hW
    have hR' (a : ℝ) (ha : 1 < a) : literalSourceSphericalGreen s a ha =
        partialResolvent (normalSourceOperator literalNormalSourceFamily s) ((a : ℂ) * (1 - (a : ℂ))) := by
      rw [literal_source_spherical_green_eq_partialResolvent]
      congr 1
      push_cast
      ring
    simpa only [R,ν,K,hR' r hr,hR' w hw] using h
  have hGRead (f : ActualPDE.L2Space H) : O (R (O.adjoint f)) =ᵐ[μ]
      fun x => ∫ y, K₀ x y * f y ∂μ :=
    weighted_measured_end_green_readout_of_compact_weight μ ν B B' hB e hE θ₀ hθOff
      O hO R W hWAdj ψ hW (fun x hx => hψ₁ ⟨x,hθC x hx,rfl⟩) K
      (compact_weighted_continuous_kernel_row_memLp ν ψ hψK K hK) hA f
  obtain ⟨φ,hφ₁,_,hφK,hφB⟩ := exists_continuous_one_zero_of_isCompact hC isClosed_empty (disjoint_empty C)
  obtain ⟨N,hNAdj,_,hN⟩ := exists_actual_real_surface_multiplier H φ φ.continuous.measurable
    (fun x => by rw [abs_of_nonneg (hφB x).1]; exact (hφB x).2)
  have hS : ∀ f : ActualPDE.L2Space H, N (S (N f)) =ᵐ[μ]
      fun x => ∫ y, (φ x : ℂ) * L x y * (φ y : ℂ) * f y ∂μ :=
    actual_cyclic_compact_weight_green_operator H g hH hGH r w hr hw φ φ.continuous hφK N hNAdj hN
  have hHRead (f : ActualPDE.L2Space H) : J (S (J.adjoint f)) =ᵐ[μ]
      fun x => ∫ y, L₀ x y * f y ∂μ := by
    have hMP : MeasurePreserving id (μ.restrict univ) (μ.restrict univ) := MeasurePreserving.id _
    exact weighted_measured_end_green_readout_of_compact_weight μ μ univ univ MeasurableSet.univ id hMP
      θ₀ (by simp) J hJ S N hNAdj φ hN (fun x hx => hφ₁ (hθC x hx)) L
      (compact_weighted_continuous_kernel_row_memLp μ φ hφK L hL) hS f
  intro f
  have hOAdj : O.adjoint = U.adjoint.comp J.adjoint := by
    rw [← hOO,show O' = J.comp U from rfl,adjoint_comp]
  have hRead := hGRead f
  rw [hOAdj] at hRead
  filter_upwards [hRead,hHRead f,Lp.coeFn_sub (J (T (R (U.adjoint (J.adjoint f))))) (J (S (J.adjoint f)))] with x hx hy hSub
  rw [hSub,Pi.sub_apply]
  change O (R (U.adjoint (J.adjoint f))) x - J (S (J.adjoint f)) x = _
  change O (R (U.adjoint (J.adjoint f))) x = ∫ y, K₀ x y * f y ∂μ at hx
  rw [hx,hy]
  have hRowMem (F : OrbitSurface H → ℂ) (hF : Continuous F) :
      MemLp (fun y => F y * (θ₀ y : ℂ)) 2 μ := by
    let : IsFiniteMeasure (μ.restrict C) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact hC.measure_lt_top⟩
    obtain ⟨M,hMF⟩ := (hC.image hF.norm).bddAbove
    have hBound (y : OrbitSurface H) (hy : y ∈ C) : ‖F y * (θ₀ y : ℂ)‖ ≤ max 0 M := by
      simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,θ₀,abs_mul]
      have h := (hMF ⟨y,hy,rfl⟩).trans (le_max_right 0 M)
      have hθ := mul_le_mul (hτB y) (hθB y) (abs_nonneg _) zero_le_one
      exact (mul_le_mul h (hθ.trans_eq (one_mul _)) (mul_nonneg (abs_nonneg _) (abs_nonneg _))
        (le_max_left _ _)).trans_eq (mul_one _)
    have hMeas : Measurable (fun y => F y * (θ₀ y : ℂ)) :=
      hF.measurable.mul (Complex.continuous_ofReal.measurable.comp (hτm.mul hθm))
    have hM : MemLp (fun _ : OrbitSurface H => max 0 M) 2 (μ.restrict C) := memLp_const _
    have hMem : MemLp (fun y => F y * (θ₀ y : ℂ)) 2 (μ.restrict C) := by
      apply hM.mono' hMeas.aestronglyMeasurable
      filter_upwards [ae_restrict_mem hC.measurableSet] with y hy
      simpa only [Real.norm_of_nonneg (le_max_left 0 M)] using hBound y hy
    have hInd : C.indicator (fun y => F y * (θ₀ y : ℂ)) = fun y => F y * (θ₀ y : ℂ) := by
      funext y
      by_cases hy : y ∈ C
      · exact indicator_of_mem hy _
      · simp only [indicator_of_notMem hy,θ₀,hτ y hy,zero_mul,Complex.ofReal_zero,mul_zero]
    exact hInd ▸ (memLp_indicator_iff_restrict hC.measurableSet).mpr hMem
  have hA₁ : Integrable (fun y => K₀ x y * f y) μ := by
    have h := hRowMem (fun y => (θ₀ x : ℂ) * K (e x) (e y))
      ((hK.comp (continuous_const.prodMk e.continuous)).const_mul _)
    exact h.integrable_mul (Lp.memLp f)
  have hA₂ : Integrable (fun y => L₀ x y * f y) μ := by
    have h := hRowMem (fun y => (θ₀ x : ℂ) * L x y)
      ((hL.comp (continuous_const.prodMk continuous_id)).const_mul _)
    exact h.integrable_mul (Lp.memLp f)
  rw [← integral_sub hA₁ hA₂]
  apply integral_congr_ae
  exact Eventually.of_forall fun y => by simp only [K₀,L₀,θ₀]; ring

end WP.V5.Spectral.SchulzeExact
