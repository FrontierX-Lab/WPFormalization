import Papers.WP.Proof.Geometry.ActualCylinderCompact.Generator
import Papers.WP.Proof.Geometry.ActualCuspCalibration.BoundaryUnfolding

noncomputable section
set_option autoImplicit false
open Set Filter MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal
namespace WP.V5.Stage1.CylinderAreaEstimate
open WP.V5.Stage1.CylinderCalibration WP.V5.Stage1.CylinderCompact WP.V5.Stage1.PeriodicPartition
open WP.V5.Stage1.CuspPartitionArea WP.V5.Stage1.CuspCalibration
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.Axial WP.Geometry.HyperbolicModel.Axial.Classification

/-- The actual hyperbolic period partition, in the canonical original frame. -/
def cylinderWeight (g:SL(2,ℝ)) (hg:2 < |Matrix.trace g.val|) (z:ℍ):ℝ≥0∞:=
  ENNReal.ofReal (periodWeight (translationLength g) (waistTime (normalizedPoint g hg z)))

theorem cylinderWeight_measurable (g:SL(2,ℝ)) (hg:2 < |Matrix.trace g.val|):
    Measurable (cylinderWeight g hg):=by
  apply ENNReal.continuous_ofReal.measurable.comp
  apply (periodWeight_contDiff (translationLength g)).continuous.measurable.comp
  have he:(fun z:ℍ=>waistTime (normalizedPoint g hg z))=
      (fun z:ℍ=>(globalCoordinates (normalizedPoint g hg z)).1):=by
    funext z
    exact (globalCoordinates_fst _).symm
  rw [he]
  exact (globalCoordinates.continuous.fst.comp (continuous_const_smul _)).measurable

theorem cylinderWeight_toReal (g:SL(2,ℝ)) (hg:2 < |Matrix.trace g.val|) (z:ℍ):
    (cylinderWeight g hg z).toReal=periodWeight (translationLength g) (waistTime (normalizedPoint g hg z)):=
  ENNReal.toReal_ofReal (periodWeight_bounds _ _).1

/-- The true original generator has no finite-order or double-cover loss. -/
theorem hyperbolic_powerParameter_bijective (g:SL(2,ℝ)) (hg:2 < |Matrix.trace g.val|):
    Function.Bijective (powerParameter g):=by
  constructor
  · intro m n hmn
    have hv:g^m=g^n:=congrArg Subtype.val hmn
    let z0:ℍ:=⟨Complex.I,by norm_num⟩
    have ht:=congrArg (fun a:SL(2,ℝ)=>waistTime (normalizedPoint g hg (a • z0))) hv
    rw [normalized_generator_time,normalized_generator_time] at ht
    have he:(m:ℝ)=(n:ℝ):=by nlinarith [translationLength_pos g hg]
    exact Int.cast_injective he
  · intro a
    obtain ⟨n,hn⟩:=Subgroup.mem_zpowers_iff.mp a.property
    exact ⟨n,Subtype.ext hn⟩

/-- Sum-one on the literal actual cyclic matrix subgroup, with genuine
summability inherited from the scalar period partition. -/
theorem cylinderWeight_partition (g:SL(2,ℝ)) (hg:2 < |Matrix.trace g.val|) (z:ℍ):
    (∑'a:Subgroup.zpowers g,cylinderWeight g hg (a • z))=1:=by
  let e:ℤ≃Subgroup.zpowers g:=Equiv.ofBijective (powerParameter g) (hyperbolic_powerParameter_bijective g hg)
  have hs:=actual_generator_weight_summable g hg z
  have he:=ENNReal.ofReal_tsum_of_nonneg
    (fun k:ℤ=>(periodWeight_bounds (translationLength g)
      (waistTime (normalizedPoint g hg (g^k • z)))).1) hs
  rw [actual_generator_weight_sum_one,ENNReal.ofReal_one] at he
  calc
    _=∑'k:ℤ,cylinderWeight g hg (g^k • z):=(e.tsum_eq _).symm
    _=1:=he.symm

/-- The computed group equality may be used without changing any quotient
metric, sigma algebra or physical generator. -/
theorem cylinderWeight_partition_of_group_eq
    (Gamma:Subgroup SL(2,ℝ)) (g:SL(2,ℝ)) (hg:2 < |Matrix.trace g.val|)
    (hG:Gamma=Subgroup.zpowers g) (z:ℍ):
    (∑'a:Gamma,cylinderWeight g hg (a • z))=1:=by
  subst Gamma
  exact cylinderWeight_partition g hg z

/-- Exact WEIGHTED area of an actual quotient subset, never the area of
an entire periodic lift or an assumed finite full cyclic quotient. -/
theorem cylinderWeight_region_area
    (Gamma:Subgroup SL(2,ℝ)) [DiscreteTopology Gamma] [IsCancelSMul Gamma ℍ]
    (g:SL(2,ℝ)) (hg:2 < |Matrix.trace g.val|) (hG:Gamma=Subgroup.zpowers g)
    (A:Set (OrbitSurface Gamma)) (hA:MeasurableSet A):
    (∫⁻z in OrbitSurface.projection Gamma ⁻¹' A,cylinderWeight g hg z)=OrbitSurface.area Gamma A:=
  actual_orbit_partition_region_area Gamma _ (cylinderWeight_measurable g hg)
    (cylinderWeight_partition_of_group_eq Gamma g hg hG) A hA

/-- Exact independent H1 partition, using the existing pointwise actual
fundamental domain, not volume-a.e. transversal data. -/
theorem cylinderWeight_region_hausdorff
    (Gamma:Subgroup SL(2,ℝ)) [DiscreteTopology Gamma] [IsCancelSMul Gamma ℍ]
    (g:SL(2,ℝ)) (hg:2 < |Matrix.trace g.val|) (hG:Gamma=Subgroup.zpowers g)
    (T:Set (OrbitSurface Gamma)) (hT:MeasurableSet T):
    (∫⁻z in OrbitSurface.projection Gamma ⁻¹' T,cylinderWeight g hg z
      ∂(Measure.hausdorffMeasure 1:Measure ℍ))=
      (Measure.hausdorffMeasure 1:Measure (OrbitSurface Gamma)) T:=
  orbit_partition_region_hausdorff Gamma _ (cylinderWeight_measurable g hg)
    (cylinderWeight_partition_of_group_eq Gamma g hg hG) T hT

end WP.V5.Stage1.CylinderAreaEstimate
