import Papers.WP.Proof.Geometry.TwoChartLineBundle
import Papers.WP.Proof.Geometry.OnePointComplexAtlas
import Papers.WP.Proof.Topology.Clutching.ComplexPhase

noncomputable section
namespace WP.Geometry.ComplexClutching
open ProjectiveNodal WP.CircleLift Set Topology Bundle

abbrev projectiveClutchingOverlap := (lineChart false).source ∩ (lineChart true).source

theorem overlap_coordinate_ne_zero (b : PLine) (hb : b∈projectiveClutchingOverlap) :
    lineChart false b ≠ 0 := by
  intro hz
  have he := (lineChart false).left_inv hb.1
  change pointPatch false (lineChart false b)=b at he
  rw [hz] at he
  have hn : b≠((0:ℂ):PLine) := by
    simpa only [lineChart_source,pointPatch_range_inverse,mem_ofPred_eq] using hb.2
  exact hn he.symm

def overlapCoordinate : C(projectiveClutchingOverlap,ℂ) :=
  ⟨fun b => lineChart false b,
    (lineChart false).continuousOn.comp_continuous continuous_subtype_val (fun b => b.2.1)⟩

theorem overlapCoordinate_ne_zero (b : projectiveClutchingOverlap) : overlapCoordinate b≠0 :=
  overlap_coordinate_ne_zero b b.2

/-- The original boundary function is extended homogeneously on the actual finite/inverse
chart overlap. It equals f on the unit circle, and the identity boundary extends to z itself.
Its irrelevant values at the two excluded poles are one. -/
def radialClutchingScalar (f : C(Circle,ℂ)) (b : PLine) : ℂ :=
  if h : lineChart false b ≠ 0 then (‖lineChart false b‖ : ℂ)*f (phase (lineChart false b) h) else 1

theorem radialClutchingScalar_overlap (f : C(Circle,ℂ)) (b : projectiveClutchingOverlap) :
    radialClutchingScalar f b = (‖overlapCoordinate b‖ : ℂ)*
      f (phaseMap overlapCoordinate overlapCoordinate_ne_zero b) := by
  simp only [radialClutchingScalar,dite_eq_left (overlap_coordinate_ne_zero b b.2)]
  rfl

theorem radialClutchingScalar_continuousOn (f : C(Circle,ℂ)) :
    ContinuousOn (radialClutchingScalar f) projectiveClutchingOverlap := by
  apply continuousOn_iff_continuous_domRestrict.mpr
  exact ((Complex.continuous_ofReal.comp overlapCoordinate.continuous.norm).mul
    (f.continuous.comp (phaseMap overlapCoordinate overlapCoordinate_ne_zero).continuous)).congr
    (fun b => (radialClutchingScalar_overlap f b).symm)

theorem radialClutchingScalar_ne_zero (f : C(Circle,ℂ)) (hf : ∀ z,f z≠0)
    (b : PLine) (hb : b∈projectiveClutchingOverlap) : radialClutchingScalar f b≠0 := by
  rw [radialClutchingScalar_overlap f ⟨b,hb⟩]
  exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (overlapCoordinate_ne_zero ⟨b,hb⟩))) (hf _)

theorem radialClutchingScalar_finite (f : C(Circle,ℂ)) (z : ℂ) (hz : z≠0) :
    radialClutchingScalar f (z:PLine) = (‖z‖ : ℂ)*f (phase z hz) := by
  have he : lineChart false (z:PLine)=z := lineChart_pointPatch false z
  simp only [radialClutchingScalar,he,dite_eq_left hz]

theorem radialClutchingScalar_circle (f : C(Circle,ℂ)) (z : Circle) :
    radialClutchingScalar f ((z:ℂ):PLine) = f z := by
  rw [radialClutchingScalar_finite f z z.coe_ne_zero,phase_of_circle,Circle.norm_coe,
    Complex.ofReal_one,one_mul]

/-- A genuine complex line bundle on the original projective topology, built from actual
radially extended complex transition functions by Mathlib's vector-bundle construction. -/
def projectiveClutchingCore (f : C(Circle,ℂ)) (hf : ∀ z,f z≠0) :
    VectorBundleCore ℂ PLine (ℂ →L[ℂ] ℂ) Bool :=
  twoChartScalarCore (fun i => (lineChart i).source) (fun i => (lineChart i).open_source)
    exists_lineChart (radialClutchingScalar f) (radialClutchingScalar_continuousOn f)
      (radialClutchingScalar_ne_zero f hf)

abbrev ClutchingFiber (f : C(Circle,ℂ)) (hf : ∀ z,f z≠0) (b : PLine) :=
  (projectiveClutchingCore f hf).Fiber b

abbrev ClutchingTotal (f : C(Circle,ℂ)) (hf : ∀ z,f z≠0) :=
  (projectiveClutchingCore f hf).TotalSpace

theorem clutching_vectorBundle (f : C(Circle,ℂ)) (hf : ∀ z,f z≠0) :
    VectorBundle ℂ (ℂ →L[ℂ] ℂ) (ClutchingFiber f hf) := inferInstance

theorem clutching_fiber_finrank (f : C(Circle,ℂ)) (hf : ∀ z,f z≠0) (b : PLine) :
    Module.finrank ℂ (ClutchingFiber f hf b)=1 := by
  change Module.finrank ℂ (ℂ →L[ℂ] ℂ)=1
  let e : ℂ ≃L[ℂ] (ℂ →L[ℂ] ℂ) := ContinuousLinearMap.toSpanSingletonCLE
  exact e.toLinearEquiv.finrank_eq.symm.trans (Module.finrank_self ℂ)

theorem clutching_coordinate_transition_circle (f : C(Circle,ℂ)) (hf : ∀ z,f z≠0)
    (z : Circle) (v : ℂ →L[ℂ] ℂ) :
    (projectiveClutchingCore f hf).coordChange false true ((z:ℂ):PLine) v = (f z)⁻¹ • v := by
  rw [projectiveClutchingCore,twoChartScalarCore_transition,radialClutchingScalar_circle]

end WP.Geometry.ComplexClutching
