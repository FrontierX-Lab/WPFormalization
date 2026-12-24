import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.UniformLiteralCutoffChart
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.ActualPhysicalChartBump
import Mathlib.Analysis.Complex.UpperHalfPlane.Manifold

/-! One original open neighborhood is jointly injective through the
moving deck family, so a compact retained set has finitely many fixed
physical Fourier charts. -/

noncomputable section
set_option autoImplicit false

open Complex Filter Metric Set
open scoped ContDiff MatrixGroups NNReal UpperHalfPlane Topology

namespace WP.V5.Spectral.SchulzeExact

open WP.V5.Task2.CriticalMoving WP.Geometry.HyperbolicModel

/-- The original complex neighborhood of a lift is injective for every
sufficiently nearby literal original quotient. -/
theorem exists_uniform_literal_upper_neighborhood (s₀ : ℝ≥0) (z₀ : ℍ) :
    ∃ V : Set ℂ, IsOpen V ∧ (z₀ : ℂ) ∈ V ∧ V ⊆ UpperHalfPlane.upperHalfPlaneSet ∧
      ∀ᶠ s : ℝ≥0 in 𝓝 s₀,
        InjOn (OrbitSurface.projection (sourceGroup s)) (UpperHalfPlane.coe ⁻¹' V) := by
  obtain ⟨r,hr,hChart⟩ := exists_uniform_literal_cutoff_chart s₀ z₀
  have hC : ContinuousAt UpperHalfPlane.ofComplex (z₀ : ℂ) :=
    (UpperHalfPlane.contMDiffAt_ofComplex (n := (1 : ℕ)) z₀.im_pos).continuousAt
  have hNear₁ : ∀ᶠ z in 𝓝 (z₀ : ℂ), UpperHalfPlane.ofComplex z ∈ ball z₀ r := by
    have hBall : ∀ᶠ y in 𝓝 z₀, y ∈ ball z₀ r := ball_mem_nhds z₀ hr
    exact hC.eventually (by simpa only [UpperHalfPlane.ofComplex_apply] using hBall)
  have hNear₂ : ∀ᶠ z : ℂ in 𝓝 (z₀ : ℂ), 0 < z.im :=
    UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds z₀.im_pos
  obtain ⟨ε,hε,hBox⟩ := Metric.mem_nhds_iff.mp (hNear₁.and hNear₂)
  refine ⟨ball (z₀ : ℂ) ε,isOpen_ball,mem_ball_self hε,fun z hz => (hBox hz).2,?_⟩
  filter_upwards [hChart] with s hs
  refine hs.1.mono (fun z hz => ball_subset_closedBall ?_)
  simpa only [UpperHalfPlane.ofComplex_apply] using (hBox hz).1

private theorem exists_uniform_single_physical_bump (s₀ : ℝ≥0) (z₀ : ℍ) :
    ∃ (c : ℂ) (δ B : ℝ) (η : ℂ → ℝ), 0 < δ ∧ 0 ≤ B ∧
      ContDiff ℝ ∞ η ∧ HasCompactSupport η ∧ η z₀ = 1 ∧
      tsupport η ⊆ affinePhysicalSquare c δ '' (Ioo 0 1 ×ˢ Ioo 0 1) ∧
      Set.range η ⊆ Icc (0 : ℝ) 1 ∧
      (∀ z ∈ affinePhysicalSquare c δ '' (Icc 0 1 ×ˢ Icc 0 1), 0 < z.im ∧ z.im ≤ B) ∧
      ∀ᶠ s : ℝ≥0 in 𝓝 s₀, InjOn (OrbitSurface.projection (sourceGroup s))
        (UpperHalfPlane.coe ⁻¹' physicalHalfOpenSquare c δ) := by
  obtain ⟨V,hV,hz,hUpper,hInj⟩ := exists_uniform_literal_upper_neighborhood s₀ z₀
  obtain ⟨c,δ,η,hδ,hBox,hDiff,hCompact,hOne,hRange,hSupp⟩ :=
    exists_actual_physical_chart_bump z₀ V hV hz
  let Z := affinePhysicalSquare c δ '' (Icc 0 1 ×ˢ Icc 0 1)
  have hZ : IsCompact Z := (isCompact_Icc.prod isCompact_Icc).image (by unfold affinePhysicalSquare; fun_prop)
  obtain ⟨B,hB⟩ : BddAbove (Complex.im '' Z) := hZ.bddAbove_image Complex.continuous_im.continuousOn
  refine ⟨c,δ,max 0 B,η,hδ,le_max_left _ _,hDiff,hCompact,hOne,hSupp,?_,?_,?_⟩
  · rintro _ ⟨w,rfl⟩
    exact hRange w
  · intro w hw
    exact ⟨hUpper (hBox hw),(hB (mem_image_of_mem _ hw)).trans (le_max_right _ _)⟩
  · filter_upwards [hInj] with s hs
    exact hs.mono (fun x hx => hBox (image_mono (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self) hx))

/-- A common compact set of original lifts has finitely many fixed
smooth phase-square observations, with one parameter neighborhood. -/
theorem exists_uniform_finite_physical_bump_cover (s₀ : ℝ≥0) (K : Set ℍ) (hK : IsCompact K) :
    ∃ (J : Finset ℍ) (c : ℍ → ℂ) (δ B : ℍ → ℝ) (η : ℍ → ℂ → ℝ),
      (∀ z ∈ K, ∃ i ∈ J, 0 < η i z) ∧
      (∀ i ∈ J, 0 < δ i ∧ 0 ≤ B i ∧ ContDiff ℝ ∞ (η i) ∧ HasCompactSupport (η i) ∧
        tsupport (η i) ⊆ affinePhysicalSquare (c i) (δ i) '' (Ioo 0 1 ×ˢ Ioo 0 1) ∧
        Set.range (η i) ⊆ Icc (0 : ℝ) 1 ∧
        ∀ z ∈ affinePhysicalSquare (c i) (δ i) '' (Icc 0 1 ×ˢ Icc 0 1),
          0 < z.im ∧ z.im ≤ B i) ∧
      ∀ᶠ s : ℝ≥0 in 𝓝 s₀, ∀ i ∈ J, InjOn (OrbitSurface.projection (sourceGroup s))
        (UpperHalfPlane.coe ⁻¹' physicalHalfOpenSquare (c i) (δ i)) := by
  classical
  choose c δ B η hδ hB hSmooth hCompact hOne hSupp hRange hBounds hInj using
    fun z : ℍ => exists_uniform_single_physical_bump s₀ z
  let U (z : ℍ) := {w : ℍ | 0 < η z w}
  have hU (z : ℍ) : IsOpen (U z) := isOpen_lt continuous_const
    ((hSmooth z).continuous.comp UpperHalfPlane.continuous_coe)
  have hCover : K ⊆ ⋃ i, U i := fun z _ => mem_iUnion.mpr ⟨z,by simp [U,hOne z]⟩
  obtain ⟨J,hJ⟩ := hK.elim_finite_subcover U hU hCover
  refine ⟨J,c,δ,B,η,?_,fun i _ => ⟨hδ i,hB i,hSmooth i,hCompact i,hSupp i,hRange i,hBounds i⟩,?_⟩
  · intro z hzK
    obtain ⟨i,hi,hiz⟩ := mem_iUnion₂.mp (hJ hzK)
    exact ⟨i,hi,hiz⟩
  · exact (eventually_all_finset J).mpr (fun i _ => hInj i)

end WP.V5.Spectral.SchulzeExact
