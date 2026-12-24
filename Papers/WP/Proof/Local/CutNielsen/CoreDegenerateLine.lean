import Papers.WP.Proof.Local.CutNielsen.CoreInterior
import Mathlib.Analysis.Normed.Affine.AddTorsorBases

/-! A cofinite cut chamber with a nonempty axial hull cannot have
a one-dimensional core. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000
open Set
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Local.CutNielsen

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint
open WP.V5.Local.CutTree WP.V5.Local.CoreCover WP.V5.Local.BasedCarrier
open WP.V5.Local.ClusterHulls WP.External.ShortSupportingPieceGeometry
open WP.Geometry.HyperbolicGaussBonnet WP.Geometry.HyperbolicDirichlet
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.Axial
open WP.Geometry.HyperbolicModel.ConvexDomain

private theorem convex_empty_interior_on_axis {S : Set ℂ} (hS : Convex ℝ S)
    (hInt : ¬ (interior S).Nonempty) {f : ℂ →ᴬ[ℝ] ℝ} (hf : f.contLinear ≠ 0)
    {a b : ℂ} (ha : a ∈ S) (hb : b ∈ S) (hab : a ≠ b)
    (haF : f a = 0) (hbF : f b = 0) :
    ∀ x ∈ S, f x = 0 := by
  intro r hr
  by_contra hrF
  apply hInt
  apply (hS.interior_nonempty_iff_affineSpan_eq_top).mpr
  let E := affineSpan ℝ S
  have haE : a ∈ E := subset_affineSpan ℝ S ha
  have hbE : b ∈ E := subset_affineSpan ℝ S hb
  have hrE : r ∈ E := subset_affineSpan ℝ S hr
  apply top_unique
  intro z _
  let t := f z / f r
  let y := z - t • (r-a)
  have hFdir := f.contLinear_map_vsub r a
  change f.contLinear (r-a) = f r - f a at hFdir
  rw [haF,sub_zero] at hFdir
  have hy := f.contLinear_map_vsub z y
  change f.contLinear (z-y) = f z-f y at hy
  rw [show z-y = t • (r-a) by dsimp only [y]; abel,
    map_smul,smul_eq_mul,hFdir,show t*f r=f z from div_mul_cancel₀ _ hrF] at hy
  have hyF : f y=0 := by linarith only [hy]
  obtain ⟨u,hu⟩ := affine_collinear_zero hf hab haF hbF hyF
  have hyE : y ∈ E := by
    rw [hu,←AffineMap.lineMap_apply_module]
    exact AffineMap.lineMap_mem u haE hbE
  have hv : t • (r - a) ∈ E.direction :=
    E.direction.smul_mem t (AffineSubspace.vsub_mem_direction hrE haE)
  have hzE := AffineSubspace.vadd_mem_of_mem_direction hv hyE
  change t • (r-a) + y ∈ E at hzE
  rwa [show t • (r-a) + y = z by dsimp only [y]; abel] at hzE

variable (Gamma : SurfaceGroup) {m : ℕ} (cut : Fin m → PSLAxis Gamma)
  (c : Vertex Gamma cut)

/-- Nonemptiness of the actual axes suffices for the interior condition
in the cofinite Nielsen dictionary. -/
theorem cut_core_interior_nonempty_of_axial (hs : IsSimpleCut Gamma cut)
    (hCo : IsCofinite Gamma) (QG : QuotientGeometrySpecification Gamma)
    (hAx : (axialUnion (componentSurface Gamma cut c).val.group).Nonempty) :
    (interior (coreDomain (componentSurface Gamma cut c).val.group)).Nonempty := by
  let K := coreDomain (componentSurface Gamma cut c).val.group
  let C := componentClosure Gamma cut c
  by_contra hInt
  obtain ⟨z,hz⟩ := hAx
  obtain ⟨L,hL,_,hSub⟩ :=
    axialUnion_covered_by_complete_lines (componentSurface Gamma cut c).val.group z hz
  obtain ⟨γ,hγ,he⟩ := hL
  obtain ⟨P,hP⟩ := WP.V5.Stage1.FirstExteriorArc.exists_frame_range γ hγ
  have hLine : range (conjugateAxis P) ⊆ K :=
    fun _ hy => hull_contains _ (hSub (he ▸ (hP.symm ▸ hy)))
  obtain ⟨f,hf,hZero⟩ := exists_affine_of_isLine
    (show IsLine (range (conjugateAxis P)) from ⟨_,isometry_conjugateAxis P,rfl⟩)
  have hzEq : {y : ℍ | f (klein y) = 0} = range (conjugateAxis P) := by
    ext y
    exact hZero y
  let a := klein (conjugateAxis P 0)
  let b := klein (conjugateAxis P 1)
  have hab : a ≠ b := fun h => zero_ne_one ((isometry_conjugateAxis P).injective (klein_injective h))
  have hImg : ¬ (interior (klein '' K)).Nonempty := by
    rintro ⟨w,hw⟩
    obtain ⟨u,_,rfl⟩ := interior_subset hw
    apply hInt
    refine ⟨u,?_⟩
    rw [←preimage_interior_klein_image]
    exact hw
  have hZeroK (y : ℍ) (hy : y ∈ K) : f (klein y) = 0 :=
    convex_empty_interior_on_axis (convex_klein_image K (coreDomain_convex _)) hImg hf
      ⟨_,hLine (mem_range_self 0),rfl⟩ ⟨_,hLine (mem_range_self 1),rfl⟩ hab
      ((hZero _).mpr (mem_range_self 0)) ((hZero _).mpr (mem_range_self 1))
      _ ⟨_,hy,rfl⟩
  have hInC : (interior C).Nonempty := by
    change (interior (closure (componentRegion Gamma cut c))).Nonempty
    rw [interior_closure_componentRegion]
    exact componentRegion_nonempty Gamma cut c
  have hNo : ¬ C ⊆ K := fun h => hInt (hInC.mono (interior_mono h))
  obtain ⟨x,hx,hxOut⟩ := not_subset.mp hNo
  have hxF : f (klein x) ≠ 0 := fun e => hxOut (hLine ((hZero x).mp e))
  rcases lt_or_gt_of_ne hxF with hn | hp
  · have he' : {y : ℍ | (-f) (klein y) = 0} = range (conjugateAxis P) := by
      simpa only [ContinuousAffineMap.neg_apply,neg_eq_zero] using hzEq
    exact no_cut_chamber_point_beyond_core_support Gamma cut c hs QG hCo (-f) P
      (fun y hy => by simp only [ContinuousAffineMap.neg_apply,hZeroK y hy,neg_zero,le_refl])
      he' hLine hx (by simpa only [ContinuousAffineMap.neg_apply,neg_pos] using hn)
  · exact no_cut_chamber_point_beyond_core_support Gamma cut c hs QG hCo f P
      (fun y hy => (hZeroK y hy).le) hzEq hLine hx hp

end WP.V5.Local.CutNielsen
