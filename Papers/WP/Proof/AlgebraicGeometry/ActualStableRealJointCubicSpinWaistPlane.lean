import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicSpinWaistMass

/-! The Jacobian of the physical rectangle in the normalized complex plane. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter Metric
open scoped Manifold ContDiff Topology
open WP.Geometry.Prestable WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale ComplexEtale.Forget ComplexEtale.Forget.Fibre
local notation "G₀" => Spec (CommRingCat.of ℂ)

namespace Surface

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.FN
open WP.V5.Stage1 WP.V5.Stage1.CoherentLift
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicBoundary
open WP.V5.Local.ConformalWitness.FilledComplex
open WP.V5.Local.ConformalWitness.CuspDiskFamily
open Physical.Holonomy.Goldman.Periods.Filling
open Physical.Holonomy.Goldman.Periods.Filling.Developing
open WP.Analysis.PlanarRegularity WP.Analysis.PlanarRegularity.Beltrami
open scoped UpperHalfPlane MatrixGroups
open IsManifold Set

local notation "𝔻₀" => Metric.ball (0 : ℂ) 1

open WP.V5.GenuineChildCut WP.V5.Local.BorderedWP WP.V5.Local.WPSource
open WP.Geometry.Cohomology Physical Pieces

namespace Path

variable {g n : ℕ} {hr : 2 < 2 * g + n}
local notation "V" => RealModel (WP.dimension g n)
local notation "Y" => Model (WP.dimension g n)
local notation "c₀" => complexify (WP.dimension g n)
variable {i : Index (families hr)}
local notation "Y₀" u:max => Pieces.curve (domains hr) i (c₀ u)

local notation "Rₙ" => actualWPReference g n hr
local notation "Pₙ" => actualWPPeripheral g n hr
local notation "Raw" => MarkedRepresentation Pₙ 0
local notation "SL₂" => SL(2, ℝ)
local notation "Cₛ" => CompleteSurface (Subtype.val (Rₙ))
local notation "π₀" => referenceProjection (Rₙ)
local notation "Uₙ" => StableMarkedCurveFamily G₀ g n

open Physical.Holonomy Physical.Holonomy.Goldman Physical.Holonomy.Goldman.Periods
open Origin WP.V5.Local.BorderedSource WP.V5.BoundaryRelabelProposal WP.V5.Local.Statements
open SmoothCurves Leading.Fixed Leading.Fixed.Full MeasureTheory

open Variation Physical.Liouville

local notation "base₁" => StableMarkedFamilyOver.family (Pieces.family (domains hr) i)
local notation "pr" => PointedPrestableFamily.projection (StableMarkedCurveFamily.prestable base₁)
local notation "X₀" => PointedPrestableFamily.curve (StableMarkedCurveFamily.prestable base₁)

local notation "Wₙ" => Deck (Subtype.val (Rₙ))
variable {x : RealModel (WP.dimension g n)}
    [Smooth ((domains hr).curve i (complexify (WP.dimension g n) x)).prestable.projection]
    (flow : MarkedFlow hr i x)


def waistMap (z : ℂ) := waistPlane (Complex.measurableEquivRealProd z)

theorem waist_map_eq (z : ℂ) : waistMap z = Real.exp z.im * ((z.re : ℂ) + Complex.I) :=
  waist_plane_eq _

theorem waist_map_differentiable (z : ℂ) : DifferentiableAt ℝ waistMap z := by
  rw [show waistMap = fun w : ℂ => Real.exp w.im * ((w.re : ℂ) + Complex.I) from
    funext waist_map_eq]
  fun_prop

theorem waist_map_det (z : ℂ) : (fderiv ℝ waistMap z).det = Real.exp z.im ^ 2 := by
  let M := fderiv ℝ waistMap z
  have h : M.det = (M 1).re * (M Complex.I).im - (M 1).im * (M Complex.I).re := by
    rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
    simp [LinearMap.toMatrix_apply, mul_comm]
  have he := Complex.ofRealCLM.hasFDerivAt.comp z
    ((Real.hasDerivAt_exp z.im).comp_hasFDerivAt z Complex.imCLM.hasFDerivAt)
  have hr := (Complex.ofRealCLM.hasFDerivAt.comp z Complex.reCLM.hasFDerivAt).add_const Complex.I
  have hm := he.mul hr
  change M.det = _
  rw [h]
  have hi (w : ℂ) : M w =
      Real.exp z.im * (w.re : ℂ) + ((z.re : ℂ) + Complex.I) *
        ((Real.exp z.im * w.im : ℝ) : ℂ) := by
    unfold M
    rw [show waistMap = fun w : ℂ => Real.exp w.im * ((w.re : ℂ) + Complex.I) from
      funext waist_map_eq]
    exact congrArg (fun L : ℂ →L[ℝ] ℂ => L w) hm.fderiv
  rw [hi, hi]
  simp [pow_two,-Complex.ofReal_exp]

theorem waist_map_injective : Function.Injective waistMap := by
  intro z w h
  rw [waist_map_eq,waist_map_eq] at h
  have he : z.im = w.im := by simpa [-Complex.ofReal_exp] using congrArg Complex.im h
  have hr : z.re = w.re := by
    simpa [-Complex.ofReal_exp,he,(Real.exp_pos w.im).ne'] using congrArg Complex.re h
  exact Complex.ext hr he

def waistRegion (L : ℝ) := waistMap '' (Complex.measurableEquivRealProd ⁻¹' waistRectangle L)

theorem waist_region_measurable (L : ℝ) : MeasurableSet (waistRegion L) :=
  ((measurableSet_Icc.prod measurableSet_Ico).preimage
    Complex.measurableEquivRealProd.measurable).image_of_continuousOn_injOn
    (fun z _ => (waist_map_differentiable z).continuousAt.continuousWithinAt)
    waist_map_injective.injOn

theorem waist_region_upper {L : ℝ} {z : ℂ} (hz : z ∈ waistRegion L) : 0 < z.im := by
  obtain ⟨w,_,rfl⟩ := hz
  exact (waistLift _).im_pos

theorem MarkedFlow.waist_region_injective {T : SL₂} {L : ℝ}
    (hinj : InjOn (flow.waistFibre T) (waistRectangle L)) :
    InjOn (flow.projection ∘ waistChart T) (waistRegion L) := by
  rintro _ ⟨u,hu,rfl⟩ _ ⟨v,hv,rfl⟩ he
  apply congrArg waistPlane
  apply hinj hu hv
  simp only [Function.comp_apply,waistMap,waistPlane,waist_chart_at] at he
  exact he

theorem MarkedFlow.waist_area_eq (hc : MarkedFlow.Control hr i flow) (T : SL₂)
    (v : V) (L : ℝ) :
    (∫ p in waistRectangle L, flow.waistArea hc T v p) =
      ∫ w in waistRegion L, flow.waistTrace hc T v w := by
  have hs : MeasurableSet (Complex.measurableEquivRealProd ⁻¹' waistRectangle L) :=
    (measurableSet_Icc.prod measurableSet_Ico).preimage Complex.measurableEquivRealProd.measurable
  rw [waistRegion,integral_image_eq_integral_abs_det_fderiv_smul volume hs
    (fun z _ => (waist_map_differentiable z).hasFDerivAt.hasFDerivWithinAt)
    waist_map_injective.injOn]
  simp_rw [waist_map_det,abs_of_nonneg (sq_nonneg (_ : ℝ)),smul_eq_mul]
  exact (Complex.volume_preserving_equiv_real_prod.setIntegral_preimage_emb
    Complex.measurableEquivRealProd.measurableEmbedding (flow.waistArea hc T v)
    (waistRectangle L)).symm

end Path
end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
