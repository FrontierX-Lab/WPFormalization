import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicActualRegularLevelBoundary
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicLevelLocalConnected

/-! Local connectedness upstairs and on the original quotient level. -/

noncomputable section
set_option autoImplicit false
open Set Filter Metric Topology
open scoped ContDiff UpperHalfPlane MatrixGroups

namespace WP.Spectral.RelativeGeodesic

open WP.Geometry.HyperbolicModel Axial ConvexDomain
open WP.Geometry.HyperbolicGaussBonnet
open WP.V5.Task2.CriticalMoving

lemma regular_klein_coordinate (f : ℂ → ℝ) (x : ℍ)
    (hf : ContDiffOn ℝ ∞ f ActualPDE.upperHalfPlaneSet)
    (hd : fderiv ℝ f (x : ℂ) ≠ 0) :
    ContDiffAt ℝ ∞ (f ∘ inverseKlein) (klein x) ∧
      fderiv ℝ (f ∘ inverseKlein) (klein x) ≠ 0 := by
  let F : ℂ → ℝ := f ∘ inverseKlein
  have hx : (x : ℂ) ∈ ActualPDE.upperHalfPlaneSet := x.im_pos
  have hopen : IsOpen ActualPDE.upperHalfPlaneSet :=
    isOpen_lt continuous_const Complex.continuous_im
  have hF : ContDiffAt ℝ ∞ F (klein x) := by
    apply ContDiffAt.comp (klein x) _ (actual_inverseKlein_contDiffAt _ (klein_norm_lt_one x))
    rw [inverseKlein_klein]
    exact hf.contDiffAt (hopen.mem_nhds hx)
  refine ⟨hF, ?_⟩
  intro hh
  change fderiv ℝ F (klein x) = 0 at hh
  have heq : (F ∘ totalKleinChart) =ᶠ[𝓝 (x : ℂ)] f := by
    filter_upwards [hopen.mem_nhds hx] with w hw
    let z : ℍ := ⟨w, hw⟩
    change f (inverseKlein (klein z)) = f w
    rw [inverseKlein_klein]
  apply hd
  have hder := (hF.differentiableAt (by simp)).hasFDerivAt.comp (x : ℂ)
    (totalKleinChart_contDiff.differentiable (by simp) (x : ℂ)).hasFDerivAt
  rw [← heq.fderiv_eq, hder.fderiv]
  change (fderiv ℝ F (klein x)).comp _ = 0
  rw [hh, ContinuousLinearMap.zero_comp]

/-- The actual upstairs regular level has locally connected neighborhoods
in every original interior and physical-boundary chart. -/
theorem locallyConnectedSpace_actual_klein_regular_level (C : Set ℍ) (o : ℍ)
    (hc : IsClosed C) (hconv : GeodesicallyConvex C)
    (ho : o ∈ interior C) (hgeo : LocallyGeodesicBoundary C)
    (f : ℂ → ℝ) (r : ℝ) (hf : ContDiffOn ℝ ∞ f ActualPDE.upperHalfPlaneSet)
    (hreg : RegularRelativeLevel C f r) :
    LocallyConnectedSpace (klein '' {x ∈ C | f (x : ℂ) = r}) := by
  let S := klein '' {x ∈ C | f (x : ℂ) = r}
  have hS (w : ℂ) :
      w ∈ S ↔ w ∈ klein '' C ∧ f (inverseKlein w) = r := by
    constructor
    · rintro ⟨x, ⟨hx, hfx⟩, rfl⟩
      exact ⟨mem_image_of_mem _ hx, by rwa [inverseKlein_klein]⟩
    · rintro ⟨⟨x, hx, rfl⟩, hfx⟩
      exact ⟨x, ⟨hx, by simpa only [inverseKlein_klein] using hfx⟩, rfl⟩
  apply locallyConnectedSpace_iff_connected_subsets.mpr
  intro y U hU
  obtain ⟨x, ⟨hx, hfx⟩, hxy⟩ := y.property
  by_cases hxI : x ∈ interior C
  · let N := klein '' interior C
    have hN : IsOpen N := klein_chart_openEmbedding.isOpenMap _ isOpen_interior
    have hyN : (y : ℂ) ∈ N := ⟨x, hxI, hxy⟩
    have hd := hreg.1 x hx hfx
    obtain ⟨hsmooth, hnz⟩ := regular_klein_coordinate f x hf hd
    obtain ⟨g, e, he, hcoords, _⟩ :=
      exists_smooth_interior_level_chart (f ∘ inverseKlein) (klein x) hsmooth hnz
    apply exists_connected_level_neighborhood S y N hN hyN e (hxy ▸ he)
      r univ (convex_univ : Convex ℝ (univ : Set ℝ)) _ U hU
    intro w hw
    have hwC : w ∈ klein '' C := image_mono interior_subset hw
    rw [hS, and_iff_right hwC, hcoords]
    simp
  · have hxF : x ∈ frontier C := by
      rw [frontier, hc.closure_eq]
      exact ⟨hx, hxI⟩
    obtain ⟨ρ, e, hρ, he, _, hF, hE, _⟩ :=
      exists_actual_regular_level_boundary_chart C o x hc hconv ho hgeo hxF f r hreg hfx hf
    have hyN : (y : ℂ) ∈ ball (klein x) ρ := hxy ▸ mem_ball_self hρ
    apply exists_connected_level_neighborhood S y (ball (klein x) ρ)
      isOpen_ball hyN e (hxy ▸ he) r (Iic 0) (convex_Iic 0) _ U hU
    intro w hw
    rw [hS, hE _ hw, ← hF w]
    simp [and_comm]

end WP.Spectral.RelativeGeodesic
