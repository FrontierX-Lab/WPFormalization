import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.ActualCyclicAreaData
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.ActualCyclicRadialCutoffReference
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.ActualGreenCutoffWorldSupport

/-! A literal cutoff on the original end has its compact transition
and its genuine closed reference supported in the actual model. -/

noncomputable section
set_option autoImplicit false

open Set Filter MeasureTheory
open scoped MatrixGroups UpperHalfPlane ContDiff Topology

namespace WP.V5.Spectral.SchulzeExact

open WP.Geometry.HyperbolicModel WP.V5.Task2.CriticalMoving

/-- If the original outer cutoff is nonzero throughout the positive
interior of the retained band, its closed transition is in the same
actual embedded end. -/
theorem actual_cyclic_band_subset_of_outer_world_cutoff {H : Subgroup SL(2, ℝ)}
    (V : Set ℍ) (f : OrbitSurface H → ℝ)
    (hWorld : tsupport (actualGreenEndCutoffLift V f) ⊆ V)
    (p : ℝ × ℝ → ℍ) (u A : ℝ) (hu : 0 < u) (hA : 0 < A)
    (hp : ContinuousOn p (Ioi (0 : ℝ) ×ˢ (univ : Set ℝ)))
    (hRead : ∀ a ∈ Ioo (0 : ℝ) u, ∀ t,
      actualGreenEndCutoffLift V f (p (a,t)) ≠ 0) :
    MapsTo p (Icc A u ×ˢ Icc 0 1) V := by
  intro y hy
  have hY : y.1 ∈ Ioi (0 : ℝ) := hA.trans_le hy.1.1
  have hD : y.1 ∈ closure (Ioo (0 : ℝ) u) := by
    rw [closure_Ioo hu.ne]
    exact ⟨hY.le,hy.1.2⟩
  let q (a : ℝ) := p (a,y.2)
  have hq : ContinuousOn q (Ioi (0 : ℝ)) :=
    hp.comp (continuous_id.prodMk continuous_const).continuousOn (fun a ha => ⟨ha,mem_univ _⟩)
  have hqAt : ContinuousWithinAt q (Ioo (0 : ℝ) u) y.1 :=
    (hq y.1 hY).mono Ioo_subset_Ioi_self
  have hOut : MapsTo q (Ioo (0 : ℝ) u) (Function.support (actualGreenEndCutoffLift V f)) :=
    fun a ha => hRead a ha y.2
  exact hWorld ((hqAt.mem_closure hD hOut) :
    p (y.1,y.2) ∈ closure (Function.support (actualGreenEndCutoffLift V f)))

set_option maxHeartbeats 1300000 in
-- Each plateau is read in the same physical band of the true model.
/-- The original cyclic cutoff determined by an exact whole period
profile satisfies the actual smooth closed reference cutoff data. -/
theorem ActualCyclicAreaData.cutoff_reference
    {H G : Subgroup SL(2, ℝ)} [DiscreteTopology H] [IsCancelSMul H ℍ]
    [DiscreteTopology G] [IsCancelSMul G ℍ]
    {p : ℝ × ℝ → ℍ} {U : Set ℝ} (P : ActualCyclicAreaData H p U) (hHG : H ≤ G)
    (V : Set ℍ) (hV : IsOpen V)
    (hSat : OrbitSurface.projection H ⁻¹' (OrbitSurface.projection H '' V) = V)
    (hFibre : ∀ x ∈ V, ∀ y ∈ V, OrbitSurface.projection G x = OrbitSurface.projection G y →
      OrbitSurface.projection H x = OrbitSurface.projection H y)
    (χ : OrbitSurface G → ℝ) (hχ : ContDiffOn ℝ ∞
      (ActualPDE.zeroExtendedLift G (fun q => (χ q : ℂ))) ActualPDE.upperHalfPlaneSet)
    (hBounds : ∀ q, |χ q| ≤ 1) (hSupp : tsupport χ ⊆ OrbitSurface.projection G '' V)
    (hWorld : tsupport (actualGreenEndCutoffLift V χ) ⊆ V)
    (κ : ℝ → ℝ) (A B : ℝ) (hA : 0 < A)
    (hLeft : ∀ x ≤ A, κ x = 1) (hRight : ∀ x ≥ B, κ x = 0)
    (hRead : ∀ x : ℝ × ℝ, x.1 ∈ U → actualGreenEndCutoffLift V χ (p x) = κ x.1) :
    ActualEndReferenceCutoff H G hHG V (actualCyclicCutoff H G hHG V χ) := by
  let f := actualCyclicCutoff H G hHG V χ
  let q := OrbitSurface.projection H ∘ p
  let C := q '' (Icc A B ×ˢ Icc 0 1)
  have hBand : Icc A B ⊆ U := fun _ hx => P.activeContainsPositive (hA.trans_le hx.1)
  have hC : IsCompact C := (isCompact_Icc.prod isCompact_Icc).image_of_continuousOn
    ((OrbitSurface.continuous_projection H).comp_continuousOn
      (P.chartContinuous.mono (prod_mono hBand (subset_univ _))))
  have hf (x : OrbitSurface H) : f x = κ (P.radial x) := by
    obtain ⟨y,hy,rfl⟩ : x ∈ q '' (U ×ˢ Ico 0 1) := by rw [P.periodCover]; exact mem_univ _
    change f (OrbitSurface.projection H (p y)) = κ (P.radial (OrbitSurface.projection H (p y)))
    rw [P.radialRead y hy.1]
    have h := congrFun (actual_cyclic_cutoff_whole_projection H G hHG V hSat χ) (p y)
    exact h.trans (hRead y hy.1)
  refine actual_cyclic_cutoff_reference_of_world H G hHG V hV hSat hFibre χ hχ hBounds hSupp hWorld
    ⟨C,hC,?_⟩
  intro x hx
  have hOut : P.radial x ∉ Icc A B := by
    intro h
    obtain ⟨y,hy,rfl⟩ : x ∈ q '' (U ×ˢ Ico 0 1) := by rw [P.periodCover]; exact mem_univ _
    change P.radial (OrbitSurface.projection H (p y)) ∈ Icc A B at h
    rw [P.radialRead y hy.1] at h
    exact hx ⟨y,⟨h,Ico_subset_Icc_self hy.2⟩,rfl⟩
  rcases lt_or_ge (P.radial x) A with h | h
  · refine ⟨1,?_⟩
    filter_upwards [P.continuousRadial.continuousAt (Iio_mem_nhds h)] with y hy
    exact (hf y).trans (hLeft _ (mem_Iio.mp hy).le)
  · have h' : B < P.radial x := lt_of_not_ge fun h' => hOut ⟨h,h'⟩
    refine ⟨0,?_⟩
    filter_upwards [P.continuousRadial.continuousAt (Ioi_mem_nhds h')] with y hy
    exact (hf y).trans (hRight _ (mem_Ioi.mp hy).le)

end WP.V5.Spectral.SchulzeExact
