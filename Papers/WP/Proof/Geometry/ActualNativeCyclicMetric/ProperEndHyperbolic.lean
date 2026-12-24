import Papers.WP.Proof.Geometry.ActualNativeCyclicMetric.ProperEndTopology
import Papers.WP.Proof.Geometry.ConjugateTubeArea
import Papers.WP.Proof.Geometry.HyperbolicCyclicQuotient
import Mathlib.Topology.Instances.AddCircle.Real

/-! Each of the two ends of the actual hyperbolic cyclic cover has
infinite physical area, away from any fixed compact core. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal

namespace WP.V5.Stage1.CyclicMetric

open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.Axial
open WP.Geometry.HyperbolicModel.Axial.CyclicCoordinates
open WP.Geometry.HyperbolicModel.Axial.Classification

variable (g : SL(2,ℝ)) (hg : 2 < |Matrix.trace g.val|)

private theorem hyperbolic_cyclic_strip_injective {B : Set ℝ} :
    InjOn (OrbitSurface.projection (Subgroup.zpowers g))
      ((coordinates g hg).symm '' (B ×ˢ Ico 0 (translationLength g))) := by
  rintro _ ⟨p,hp,rfl⟩ _ ⟨q,hq,rfl⟩ he
  have hc : cylinderMap g hg ((coordinates g hg).symm p) =
      cylinderMap g hg ((coordinates g hg).symm q) :=
    (cylinderMap_eq_iff_projection g hg _ _).mpr he
  obtain ⟨n,hn⟩ := (cylinderMap_eq_iff g hg _ _).mp hc
  have hn' := congrArg (coordinates g hg) hn
  rw [coordinates_zpow,(coordinates g hg).apply_symm_apply,(coordinates g hg).apply_symm_apply] at hn'
  have hS := congrArg Prod.snd hn'
  change p.2 + (n:ℝ)*translationLength g = q.2 at hS
  have hL := translationLength_pos g hg
  have hP : p.2 ∈ Ico 0 (translationLength g) := hp.2
  have hQ : q.2 ∈ Ico 0 (translationLength g) := hq.2
  have hSmall : |(n:ℝ)*translationLength g| < translationLength g := abs_lt.mpr
    ⟨by linarith only [hS,hP.2,hQ.1],by linarith only [hS,hP.1,hQ.2]⟩
  rw [abs_mul,abs_of_pos hL] at hSmall
  have hN : |(n:ℝ)| < 1 := by
    by_contra! h
    exact hSmall.not_ge (by simpa only [one_mul] using mul_le_mul_of_nonneg_right h hL.le)
  have hBounds := abs_lt.mp hN
  have hn₁ : (-1:ℤ) < n := by exact_mod_cast hBounds.1
  have hn₂ : n < (1:ℤ) := by exact_mod_cast hBounds.2
  have h0 : n = 0 := by omega
  simpa only [h0,zpow_zero,one_smul] using hn

/-- The phase-normalized strip of one actual cyclic period injects,
and its physical Poincare area detects an infinitely long tail. -/
theorem hyperbolic_cyclic_coordinate_area_top
    [DiscreteTopology (Subgroup.zpowers g)] [IsCancelSMul (Subgroup.zpowers g) ℍ]
    {A : Set (OrbitSurface (Subgroup.zpowers g))} (B : Set ℝ) (hB : MeasurableSet B) (hInf : (volume : Measure ℝ) B = ⊤)
    (hSub : B ×ˢ (univ : Set (AddCircle (translationLength g))) ⊆ quotientHomeomorph g hg '' A) :
    OrbitSurface.area (Subgroup.zpowers g) A = ⊤ := by
  let L := translationLength g
  let T := (coordinates g hg).symm '' (B ×ˢ Ico 0 L)
  have hMeas : MeasurableSet T := (coordinates g hg).symm.measurableEmbedding.measurableSet_image.mpr
    (hB.prod measurableSet_Ico)
  have hTarea : volume T = ⊤ := by
    change volume ((coordinates g hg).symm '' (B ×ˢ Ico 0 L)) = _
    rw [volume_image_coordinates_symm g hg (hB.prod measurableSet_Ico)]
    change (volume.prod volume) (B ×ˢ Ico 0 L) = _
    rw [Measure.prod_prod,hInf,Real.volume_Ico,sub_zero,
      ENNReal.top_mul (ENNReal.ofReal_ne_zero_iff.mpr (translationLength_pos g hg))]
  have hImage : OrbitSurface.projection (Subgroup.zpowers g) '' T ⊆ A := by
    rintro _ ⟨_,⟨p,hp,rfl⟩,rfl⟩
    have hp' : quotientHomeomorph g hg (OrbitSurface.projection (Subgroup.zpowers g)
        ((coordinates g hg).symm p)) ∈ B ×ˢ (univ : Set (AddCircle L)) := by
      rw [quotientHomeomorph_projection,(coordinates g hg).apply_symm_apply]
      exact ⟨hp.1,mem_univ _⟩
    obtain ⟨q,hq,he⟩ := hSub hp'
    exact (quotientHomeomorph g hg).injective he ▸ hq
  have h := measure_mono (μ := OrbitSurface.area (Subgroup.zpowers g)) hImage
  rw [OrbitSurface.area_image _ hMeas (hyperbolic_cyclic_strip_injective g hg),hTarea] at h
  exact top_le_iff.mp h

include hg in
theorem hyperbolic_cyclic_noncompact_region_area_top
    (H : Subgroup SL(2,ℝ)) (hH : H = Subgroup.zpowers g)
    [DiscreteTopology H] [IsCancelSMul H ℍ]
    {A : Set (OrbitSurface H)} (hA : IsClosed A)
    (hFront : IsCompact (frontier A)) (hN : ¬ IsCompact A) :
    OrbitSurface.area H A = ⊤ := by
  subst H
  let e := quotientHomeomorph g hg
  let : Fact (0 < translationLength g) := ⟨translationLength_pos g hg⟩
  have hC : IsClosed (e '' A) := e.isClosedMap _ hA
  have hF : IsCompact (frontier (e '' A)) := e.image_frontier A ▸ hFront.image e.continuous
  have hNo : ¬IsCompact (e '' A) := fun h => hN (e.isEmbedding.isCompact_iff.mpr h)
  obtain ⟨R,_,hPos | hNeg⟩ := compact_frontier_contains_cylinder_tail hC hF hNo
  · exact hyperbolic_cyclic_coordinate_area_top g hg (Ioi R) measurableSet_Ioi
      Real.volume_Ioi hPos
  · exact hyperbolic_cyclic_coordinate_area_top g hg (Iio (-R)) measurableSet_Iio
      Real.volume_Iio hNeg

end WP.V5.Stage1.CyclicMetric
