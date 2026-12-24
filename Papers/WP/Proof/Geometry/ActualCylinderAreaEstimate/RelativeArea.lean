import Papers.WP.Proof.Geometry.ActualCylinderAreaEstimate.Frame

noncomputable section
set_option autoImplicit false
open Set Filter MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal
namespace WP.V5.Stage1.CylinderAreaEstimate
open WP.V5.Stage1.CylinderCompact
open WP.Geometry.HyperbolicModel

/-- OWN relative area inequality on an ACTUAL finite-area Borel SUBSET of
its complete cyclic quotient. The original full periodic lift need not
have finite area. All non-graph boundary points are genuinely normalized
waist points; the compact field is zero there, not their H1 measure. -/
theorem actual_cyclic_subset_area_le_graph
    (Gamma:Subgroup SL(2,ℝ)) [DiscreteTopology Gamma] [IsCancelSMul Gamma ℍ]
    (g:SL(2,ℝ)) (hg:2 < |Matrix.trace g.val|) (hG:Gamma=Subgroup.zpowers g)
    (A T:Set (OrbitSurface Gamma)) (hA:MeasurableSet A) (hT:MeasurableSet T)
    (hTA:T⊆frontier A) (hfinite:OrbitSurface.area Gamma A≠⊤)
    (hzero:∀w:ℍ,OrbitSurface.projection Gamma w∈frontier A→
      OrbitSurface.projection Gamma w∉T→(normalizedPoint g hg w).re=0)
    (hlocal:∀K:Set ℍ,IsCompact K→(Measure.hausdorffMeasure 1:Measure ℍ)
      (frontier (OrbitSurface.projection Gamma ⁻¹' A)∩K)<⊤):
    OrbitSurface.area Gamma A≤(Measure.hausdorffMeasure 1:Measure (OrbitSurface Gamma)) T:=by
  let W:Set ℍ:=OrbitSurface.projection Gamma ⁻¹' A
  let Tg:Set ℍ:=OrbitSurface.projection Gamma ⁻¹' T
  have hW:MeasurableSet W:=(OrbitSurface.measurable_projection Gamma) hA
  have hTg:MeasurableSet Tg:=(OrbitSurface.measurable_projection Gamma) hT
  have hfront:OrbitSurface.projection Gamma ⁻¹' frontier A=frontier W:=
    (OrbitSurface.isOpenQuotientMap_projection Gamma).isOpenMap.preimage_frontier_eq_frontier_preimage
      (OrbitSurface.continuous_projection Gamma) A
  have hTW:Tg⊆frontier W:=by
    intro z hz
    rw [←hfront]
    exact hTA hz
  have hz:∀w∈frontier W,w∉Tg→(normalizedPoint g hg w).re=0:=by
    intro w hw hn
    apply hzero w ?_ hn
    change w∈OrbitSurface.projection Gamma ⁻¹' frontier A
    rwa [hfront]
  have harea:(∫⁻z in W,cylinderWeight g hg z)=OrbitSurface.area Gamma A:=
    cylinderWeight_region_area Gamma g hg hG A hA
  have hfin:(∫⁻z in W,cylinderWeight g hg z)≠⊤:=by rwa [harea]
  have hb (n:ℕ):
      ENNReal.ofReal |∫z in W,cylinderTest (Axial.translationLength g) (n+1:ℝ) (normalizedPoint g hg z)+
        (normalizedPoint g hg z).im^2*fderiv ℝ (cylinderTest (Axial.translationLength g) (n+1:ℝ))
          (normalizedPoint g hg z) (WP.V5.Stage1.CylinderCalibration.waistField (normalizedPoint g hg z))|≤
      (Measure.hausdorffMeasure 1:Measure (OrbitSurface Gamma)) T:=by
    rw [←cylinderWeight_region_hausdorff Gamma g hg hG T hT]
    exact framed_cylinder_divergence_le_graph g hg W Tg hW hTg hTW hz hlocal (n+1:ℝ) (by positivity)
  have hl:=cylinder_divergence_tendsto_weighted_area g hg W hfin
  rw [harea] at hl
  have ht:=ENNReal.continuous_ofReal.continuousAt.tendsto.comp hl.abs
  rw [abs_of_nonneg ENNReal.toReal_nonneg,ENNReal.ofReal_toReal hfinite] at ht
  exact le_of_tendsto ht (Eventually.of_forall hb)

end WP.V5.Stage1.CylinderAreaEstimate
