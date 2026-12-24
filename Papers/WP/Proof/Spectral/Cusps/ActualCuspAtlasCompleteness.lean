import Papers.WP.Proof.Spectral.RegularizedVariationComponents.CuspAtlasCount
import Papers.WP.Proof.Geometry.CompactConvexNoParabolic

/-! A compact core and its finitely many literal end charts enumerate
every primitive cusp class of the same complete quotient. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option warningAsError true

open Set Metric
open scoped UpperHalfPlane MatrixGroups Topology

namespace WP.V5.Stage1.RegularizedHeat.CuspAtlasCount

open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps
open WP.Geometry.HyperbolicModel.ConvexDomain WP.V5.Task2.CriticalMoving

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
variable (D : Cusps.CuspAtlas Γ)

private abbrev ClosedAtlasBand (j : Fin D.count) (Y : ℝ) :=
  Icc (0:ℝ) 1 × Icc (D.height j) (max (D.height j) Y)

private def closedAtlasBandMap (j : Fin D.count) (Y : ℝ)
    (x : ClosedAtlasBand Γ D j Y) : OrbitSurface Γ :=
  Cusps.horocyclePoint Γ (D.scaling j) x.1.val
    ⟨x.2.val,(D.height_pos j).trans_le x.2.property.1⟩

omit [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] in
private theorem isCompact_closedAtlasBand (j : Fin D.count) (Y : ℝ) :
    IsCompact (range (closedAtlasBandMap Γ D j Y)) := by
  apply isCompact_range
  apply (OrbitSurface.continuous_projection Γ).comp
  apply (continuous_const_smul (D.scaling j)).comp
  apply UpperHalfPlane.isEmbedding_coe.continuous_iff.mpr
  change Continuous (fun x : ClosedAtlasBand Γ D j Y =>
    (x.1.val : ℂ) + (x.2.val : ℂ) * Complex.I)
  fun_prop

set_option maxHeartbeats 3400000 in
-- The proof compares the compact thick remainder with every actual primitive cusp class.
/-- Completeness of the actual end charts implies exhaustiveness of their
primitive labels. Argument via the compact thick remainder and uniqueness
of the original quarter cusp. -/
theorem cuspClass_surjective : Function.Surjective (cuspClass Γ D) := by
  intro c
  let Y := 1 / (2 * Real.sinh (1/4))
  let K := D.core ∪ ⋃ j, range (closedAtlasBandMap Γ D j Y)
  have hK : IsCompact K := D.compact_core.union
    (isCompact_iUnion fun j => isCompact_closedAtlasBand Γ D j Y)
  let U := OrbitSurface.projection Γ ⁻¹' K
  have hU : Invariant Γ U := by
    intro g x hx
    change OrbitSurface.projection Γ (g • x) ∈ K
    rw [OrbitSurface.projection_smul]
    exact hx
  have hImage : imageDomain Γ U = K :=
    Set.image_preimage_eq _ (OrbitSurface.projection_surjective Γ)
  obtain ⟨δ,hδ,hGap⟩ :=
    exists_uniform_domain_displacement_gap Γ U UpperHalfPlane.I hU (hImage.symm ▸ hK)
  let e := min (δ/4) (1/4)
  have he : 0 < e := lt_min (by positivity) (by norm_num)
  have heq : e ≤ 1/4 := min_le_right _ _
  have heδ : 2*e < δ := by linarith [show e ≤ δ/4 from min_le_left _ _]
  let α := cuspClassPrimitive Γ c
  obtain ⟨p,hp⟩ := cuspRegion_nonempty Γ e he heq α.val α.property
  have hpK : p ∉ K := by
    intro hk
    obtain ⟨x,hx,rfl⟩ := hp
    have h := hGap x hk α.val α.property.1
    change dist x (α.val • x) < 2*e at hx
    linarith
  have hpOut : p ∈ univ \ D.core := ⟨mem_univ p,fun h => hpK (Or.inl h)⟩
  rw [D.exterior] at hpOut
  obtain ⟨j,w,hw⟩ := mem_iUnion.mp hpOut
  have hy : Y < w.val.2 := by
    by_contra! h
    let w' : ClosedAtlasBand Γ D j Y :=
      (⟨w.val.1,w.property.1.1,w.property.1.2.le⟩,
        ⟨w.val.2,w.property.2.le,h.trans (le_max_right _ _)⟩)
    exact hpK (Or.inr (mem_iUnion.mpr ⟨j,w',hw⟩))
  have hpQuarter : p ∈ cuspClassRegionAt Γ (1/4) c := by
    rw [cuspClassRegionAt_representative]
    obtain ⟨x,hx,rfl⟩ := hp
    refine ⟨x,?_,rfl⟩
    change dist x ((α.val : SL(2,ℝ)) • x) < 2*(1/4 : ℝ)
    change dist x ((α.val : SL(2,ℝ)) • x) < 2*e at hx
    linarith
  have hpJ : p ∈ cuspClassRegionAt Γ (1/4) (cuspClass Γ D j) := by
    change p ∈ OrbitSurface.projection Γ '' displacementRegion (D.generator j : SL(2,ℝ)) (1/4)
    rw [← projection_image_cuspPeriodStrip Γ (D.generator j) (D.scaling j) 1 (1/4)
      one_ne_zero (by norm_num) (generator_inFrame Γ D j)]
    let v := Cusps.upperPoint w.val.1 ⟨w.val.2,(D.height_pos j).trans w.property.2⟩
    change OrbitSurface.projection Γ (D.scaling j • v) = p at hw
    refine ⟨D.scaling j • v, ⟨v,?_,rfl⟩,hw⟩
    change v.re ∈ Ico 0 |(1:ℝ)| ∧ |(1:ℝ)| / (2 * Real.sinh (1/4)) < v.im
    rw [abs_one]
    have hRe : v.re = w.val.1 := by simp [v,Cusps.upperPoint,UpperHalfPlane.re]
    have hIm : v.im = w.val.2 := by simp [v,Cusps.upperPoint,UpperHalfPlane.im]
    rw [hRe,hIm]
    exact ⟨w.property.1,hy⟩
  refine ⟨j,?_⟩
  by_contra hne
  exact Set.disjoint_left.mp (cuspClassQuarterRegions_pairwiseDisjoint Γ hne) hpJ hpQuarter

end WP.V5.Stage1.RegularizedHeat.CuspAtlasCount
