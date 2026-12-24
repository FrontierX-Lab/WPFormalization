import Papers.WP.Proof.Spectral.Huang.AmbientSource.AbelKernel.SphericalSmoothness
import Papers.WP.Proof.Spectral.Huang.AmbientSource.AbelKernel.SphericalContinuity
import Papers.WP.Proof.Spectral.Huang.AmbientSource.AbelKernel.SphericalSupport
import Papers.WP.Proof.Spectral.CriticalMatching.MarkedQuotientTransport.ActualLaplacianDescent
import Papers.WP.Proof.Spectral.CriticalMatching.Trials.CompactCoreRepresentatives
import Mathlib.Analysis.Calculus.Deriv.Prod


noncomputable section
set_option autoImplicit false

open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ContDiff InnerProductSpace
open WP.V5.Local WP.V5.Local.Representation WP.V5.Task2.CriticalMoving
open WP.V5.Task2.CriticalMoving.ActualOperator WP.V5.Stage1.MarkedQuotientTransport

namespace WP.V5.AmbientSpectral

variable (Γ : SurfaceGroup) (l : SL2Lift (Deck Γ))
  [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]

local notation "Q" => ActualPDE.Surface l.group
local notation "L2" => ActualPDE.L2Space l.group
local notation "Core" => compactCoreGraph l.group

/-- The raw angular representative is genuine smooth L² data on the same
quotient whenever the original test is smooth and compactly supported. -/
theorem originalNativeAngularMean_smoothSquareIntegrable (t : ℝ) (u : Q → ℂ)
    (hu : ActualPDE.IsSmoothSquareIntegrable l.group u) (hC : HasCompactSupport u) :
    ActualPDE.IsSmoothSquareIntegrable l.group (originalNativeAngularMean Γ l t u) := by
  let w := originalNativeAngularMean Γ l t u
  have hCw : HasCompactSupport w := originalNativeAngularMean_hasCompactSupport Γ l t u hC
  have hSw : ContDiffOn ℝ (⊤ : ℕ∞) (ActualPDE.zeroExtendedLift l.group w) ActualPDE.upperHalfPlaneSet :=
    (originalNativeAngularMean_contDiffOn Γ l u hu.1).comp
      (contDiff_const.prodMk contDiff_id).contDiffOn (fun z hz => ⟨mem_univ t, hz⟩)
  exact ⟨hSw, (continuous_of_native_smooth Γ l w hSw).memLp_of_hasCompactSupport hCw⟩

/-- Spherical means of the prescribed test core stay in the domain of the
literal compact graph, by the already proved descended differential formula. -/
theorem originalNativeSphericalAverage_core_domain (t : ℝ) (y : L2 × L2)
    (hy : y ∈ Core) : ∃ d, (originalNativeSphericalAverage Γ l t y.1, d) ∈ Core := by
  obtain ⟨u, v, hu, hv, hC, hU, hFirst, _⟩ :=
    (WP.V5.Stage1.CriticalTrials.compactCoreGraph_mem_iff l.group y).mp hy
  let w := originalNativeAngularMean Γ l t u
  have hCw : HasCompactSupport w := originalNativeAngularMean_hasCompactSupport Γ l t u hC
  have hCont := continuous_of_native_smooth Γ l u hu.1
  have hw := originalNativeAngularMean_smoothSquareIntegrable Γ l t u hu hC
  obtain ⟨M, hM⟩ := bounded_of_continuous_compact Γ l u hCont hC
  obtain ⟨d, _, _, hd, hD⟩ := exists_actual_compact_laplacian l.group w hw.1 hCw
  refine ⟨hd.toLp d, (WP.V5.Stage1.CriticalTrials.compactCoreGraph_mem_iff l.group _).mpr
    ⟨w, d, hw, hd, hCw, hD, ?_, rfl⟩⟩
  rw [← hFirst, originalNativeSphericalAverage_toLp Γ l t u hCont M hM hu.2 hw.2]

theorem originalNativeSphericalAverage_inner_rev (t : ℝ) (x y : L2) :
    inner ℂ x (originalNativeSphericalAverage Γ l t y) =
      inner ℂ (originalNativeSphericalAverage Γ l t x) y := by
  let U := nativeSphericalAreaL2Equiv Γ l
  let T := actualSphericalAverage Γ t
  change inner ℂ x (U.symm (T (U y))) = inner ℂ (U.symm (T (U x))) y
  calc
    _ = inner ℂ (U x) (T (U y)) := by
      simpa only [U.apply_symm_apply] using (U.inner_map_map x (U.symm (T (U y)))).symm
    _ = inner ℂ (T (U x)) (U y) := actualSphericalAverage_inner_rev Γ t _ _
    _ = _ := by
      simpa only [U.apply_symm_apply] using U.inner_map_map (U.symm (T (U x))) y

end WP.V5.AmbientSpectral


noncomputable section
set_option autoImplicit false

open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ContDiff
open WP.V5.Local WP.V5.Local.Representation WP.V5.Task2.CriticalMoving
open WP.Geometry.HyperbolicModel.Axial

namespace WP.V5.AmbientSpectral

variable (Γ : SurfaceGroup) (l : SL2Lift (Deck Γ))
  [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]

local notation "Q" => ActualPDE.Surface l.group
local notation "pSL" => WP.Geometry.HyperbolicModel.OrbitSurface.projection l.group

/-- The spherical mean and its first time derivative are jointly continuous
on the original quotient, as follows from the smooth cover and its open
quotient map. -/
theorem originalNativeAngularMean_continuous_time_deriv (u : Q → ℂ)
    (hu : ContDiffOn ℝ (⊤ : ℕ∞) (ActualPDE.zeroExtendedLift l.group u) ActualPDE.upperHalfPlaneSet) :
    Continuous (fun p : ℝ × Q => originalNativeAngularMean Γ l p.1 u p.2) ∧
      Continuous (fun p : ℝ × Q => deriv (fun s => originalNativeAngularMean Γ l s u p.2) p.1) := by
  let F (p : ℝ × ℂ) :=
    ActualPDE.zeroExtendedLift l.group (originalNativeAngularMean Γ l p.1 u) p.2
  let U : Set (ℝ × ℂ) := univ ×ˢ ActualPDE.upperHalfPlaneSet
  let W (p : ℝ × ℍ) := (p.1, (p.2 : ℂ))
  let π (p : ℝ × ℍ) := (p.1, pSL p.2)
  have hπ : IsOpenQuotientMap π := (IsOpenQuotientMap.id (X := ℝ)).prodMap
    (WP.Geometry.HyperbolicModel.OrbitSurface.isOpenQuotientMap_projection l.group)
  have hF : ContDiffOn ℝ (⊤ : ℕ∞) F U := originalNativeAngularMean_contDiffOn Γ l u hu
  have hU : IsOpen U := isOpen_univ.prod (isOpen_lt continuous_const Complex.continuous_im)
  have hW : Continuous W := continuous_fst.prodMk (UpperHalfPlane.continuous_coe.comp continuous_snd)
  have hWU (p : ℝ × ℍ) : W p ∈ U := ⟨mem_univ _, p.2.im_pos⟩
  have hFValue (s : ℝ) (z : ℍ) : F (s, (z : ℂ)) = originalNativeAngularMean Γ l s u (pSL z) := by
    simp [F, ActualPDE.zeroExtendedLift, z.im_pos]
  constructor
  · apply hπ.continuous_comp_iff.mp
    have h := hF.continuousOn.comp_continuous hW hWU
    convert h using 1
    funext p
    exact (hFValue p.1 p.2).symm
  · apply hπ.continuous_comp_iff.mp
    have hDiff := (hF.fderiv_of_isOpen hU (m := 1) (by simp)).continuousOn.clm_apply
      (continuous_const (y := ((1 : ℝ), (0 : ℂ)))).continuousOn
    have h := hDiff.comp_continuous hW hWU
    convert h using 1
    funext p
    let G := fun s : ℝ => (s, (p.2 : ℂ))
    have hG : HasDerivAt G (1, 0) p.1 :=
      (hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 (p.2 : ℂ))
    have hDF := ((hF (W p) (hWU p)).contDiffAt (hU.mem_nhds (hWU p))).differentiableAt (by simp)
    exact (((hDF.hasFDerivAt.comp_hasDerivAt p.1 hG).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s => (hFValue s p.2).symm)).deriv)

end WP.V5.AmbientSpectral
