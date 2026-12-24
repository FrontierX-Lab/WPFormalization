import Papers.WP.Proof.Geometry.ActualUniformInjectivity.ThickProtection.Collar
import Papers.WP.Proof.Geometry.ActualUniformInjectivity.ThickProtection.Cusp
import Papers.WP.Proof.Geometry.ActualUniformInjectivity.ThickProtection.Euclidean

noncomputable section
set_option autoImplicit false
namespace WP.V5.Spectral.UniformInjectivity
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCompactCore
open WP.Geometry.HyperbolicModel.PrimitiveAxisBridge
open WP.V5.Spectral.CuspRelative WP.V5.Spectral.UniformCusps
open WP.V5.Spectral.FilledWeightCocycle WP.V5.Spectral.CollarInflation
open WP.V5.Spectral.ShortCollarSelection WP.V5.Stage1.FermiCollar
open WP.V5.Spectral.UniformInjectivityPath Set Metric
open Axial Axial.Classification FreeLoops
open scoped UpperHalfPlane MatrixGroups
variable {Gamma : SurfaceGroup}{n : ℕ}(C : LabelledCuspGeometry Gamma n)
local instance : DiscreteTopology C.lift.group := C.discrete
local instance : IsCancelSMul C.lift.group ℍ := C.free

/-- SAME complete cap-plus-collar modification is genuinely unchanged
on this fixed ORIGINAL H2 ball. Both support gaps are OWN above. -/
theorem old_factor_one_near_thick (x w : ℍ)
    (hC : ∀j : Fin C.atlas.count, OrbitSurface.projection C.lift.group x∉
      range (uniformTail C j protectedCuspDepth protectedCuspDepth_positive))
    (hL : ∀c : Classes.Primitive C.lift.group, Classes.length C.lift.group c≤collarDelta →
      OrbitSurface.projection C.lift.group x∉fourBuffer C.lift.group c)
    (hw : dist x w<protectionRadius) :
    oldModifiedFactor C (OrbitSurface.projection C.lift.group w)=1 := by
  rw [oldModifiedFactor,cap_factor_one_near_thick C x w hC hw,
    global_collar_one_near_thick C x w hL hw,one_mul]

/-- Actual unchanged tensor and its quantitative upper/lower bounds
throughout the SAME relative Euclidean disk. Height factors are retained
for the later exact cancellation against Euclidean area. -/
theorem relative_disk_weight (x : ℍ) (a : ℝ) (ha : 0≤a) (haq : a≤1/4)
    (hscale : 2*a<protectionRadius)
    (hC : ∀j : Fin C.atlas.count, OrbitSurface.projection C.lift.group x∉
      range (uniformTail C j protectedCuspDepth protectedCuspDepth_positive))
    (hL : ∀c : Classes.Primitive C.lift.group, Classes.length C.lift.group c≤collarDelta →
      OrbitSurface.projection C.lift.group x∉fourBuffer C.lift.group c)
    (z : ℂ) (hz : ‖z-(x:ℂ)‖≤a*x.im) :
    0<z.im ∧ oldWeight C z=1/z.im^2 ∧
      1/(4*x.im^2)≤oldWeight C z ∧ oldWeight C z≤4/x.im^2 := by
  have hg := relative_disk_hyperbolic_bound x a ha haq z hz
  have he : oldWeight C z=1/z.im^2 := by
    rw [oldWeight,old_factor_one_near_thick C x (UpperHalfPlane.ofComplex z) hC hL
      (hg.2.2.2.trans_lt hscale)]
  refine ⟨hg.1,he,?_,?_⟩
  · rw [he]
    apply (div_le_div_iff₀ (by positivity [x.im_pos] : 0<4*x.im^2) (sq_pos_of_pos hg.1)).mpr
    nlinarith [hg.2.2.1,x.im_pos]
  · rw [he]
    apply (div_le_div_iff₀ (sq_pos_of_pos hg.1) (sq_pos_of_pos x.im_pos)).mpr
    nlinarith [hg.2.1,x.im_pos]
end WP.V5.Spectral.UniformInjectivity
