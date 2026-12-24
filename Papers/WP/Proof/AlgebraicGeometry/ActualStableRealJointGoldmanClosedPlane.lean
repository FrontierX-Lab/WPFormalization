import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanClosedZone
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointLiouvilleMobius

/-! The properly discontinuous holomorphic action in a normalized upper half-plane. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter WP.Geometry.Cohomology
open scoped Topology ContDiff ENNReal

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale MeasureTheory WP.External.TopPairing WP.External
open OpenSmoothChartArrows WP.V5.GenuineChildCut Set
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Statements WP.V5.Local.Representation
open WP.V5.Local.Joint WPSource

namespace Physical.Holonomy.Goldman.Periods

open Pieces Pieces.Moving.FibreIntegral Physical.Liouville BorderedWP Origin
open scoped Matrix.Norms.Elementwise


open WP WP.External WP.V5.Local.BorderedSource WP.V5.BoundaryRelabelProposal
  WP.V5.Local.ConformalWitness.ScreenedFiniteCap
open WP.V5.Local.CoreMarking WP.V5.Local.CoreCover WP.V5.Local.CuspLabels
open WP.V5.Stage1.DisjointCarriers WP.V5.Stage1.CoherentLift WP.V5.Spectral.ActualCuspCountProof
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut FiniteCut.MarkedCut
open WP.Geometry.HyperbolicCusps
open scoped UpperHalfPlane MatrixGroups

open WP.V5.ActualCutFibre WP.V5.ReindexedCut WP.External.HyperbolicPacking
open FiniteCut.GlobalFactory WP.V5.Local.Statements WP.V5.Local.BorderedSource

open WP.V5.Task2.CriticalMoving.Joint (lift_action)
open scoped Pointwise

namespace Shore
open Metric Function
open Weighted

variable {Γ : SurfaceGroup} {a : PSLAxis Γ} (S : CutSides a)
    (ha : InjOn (WP.V5.Local.Representation.projection Γ ∘ a.axis) (Ico 0 a.period))


open WP.V5.Spectral.FilledWeightCocycle

def upper : Set ℂ := {z : ℂ | 0 < z.im}

theorem upper_open : IsOpen upper := isOpen_lt continuous_const Complex.continuous_im

def liftPoint (z : ℂ) : ℍ := S.normalization • UpperHalfPlane.ofComplex z

def chartPoint (x : ℍ) : ℂ := (S.normalization⁻¹ • x : ℍ)

def coverMove (g : Deck Γ) (z : ℂ) : ℂ := chartPoint S ((g : PSL2) • liftPoint S z)

theorem lift_chart (x : ℍ) : liftPoint S (chartPoint S x) = x := by
  rw [liftPoint,chartPoint,UpperHalfPlane.ofComplex_apply,smul_inv_smul]

theorem chart_lift {z : ℂ} (hz : z ∈ upper) : chartPoint S (liftPoint S z) = z := by
  rw [chartPoint,liftPoint,inv_smul_smul,UpperHalfPlane.ofComplex_apply_of_im_pos hz]

theorem chart_inside (x : ℍ) : chartPoint S x ∈ upper := (S.normalization⁻¹ • x : ℍ).im_pos

theorem lift_move (g : Deck Γ) (z : ℂ) :
    liftPoint S (coverMove S g z) = (g : PSL2) • liftPoint S z :=
  lift_chart S _

theorem chart_cont : Continuous (chartPoint S) :=
  UpperHalfPlane.continuous_coe.comp (continuous_const_smul _)

theorem lift_cont {z : ℂ} (hz : z ∈ upper) : ContinuousAt (liftPoint S) z :=
  (continuous_const_smul S.normalization).continuousAt.comp
    (UpperHalfPlane.ofComplex.continuousAt (by exact ⟨⟨z,hz⟩,mem_univ _,rfl⟩))

theorem move_hol (g : Deck Γ) (z : ℂ) (hz : z ∈ upper) :
    DifferentiableAt ℂ (coverMove S g) z := by
  obtain ⟨P,hP⟩ := QuotientGroup.mk_surjective (g : PSL2)
  have he : coverMove S g = mobiusComplex (S.normalization⁻¹ * P * S.normalization) := by
    funext y
    simp only [coverMove,chartPoint,liftPoint,mobiusComplex,← hP,mul_smul]
    rfl
  rw [he]
  exact (mobius_derivative _ hz).1

theorem moving : Action upper (coverMove S) := by
  refine ⟨upper_open,fun _ _ _ => chart_inside S _,?_,?_,?_,?_⟩
  · intro z hz
    rw [coverMove,Subgroup.coe_one,one_smul,chart_lift S hz]
  · intro g d z _
    change chartPoint S (((g*d : Deck Γ) : PSL2) • liftPoint S z) =
      chartPoint S ((g : PSL2) • liftPoint S (coverMove S d z))
    rw [Subgroup.coe_mul,mul_smul,lift_move]
  · intro g z hz
    have h : DifferentiableOn ℂ (coverMove S g) upper :=
      fun y hy => (move_hol S g y hy).differentiableWithinAt
    exact (h.analyticAt (upper_open.mem_nhds hz)).contDiffAt.restrict_scalars ℝ
  intro K L hK hk hL hl
  let _ : DiscreteTopology (Deck Γ) := Γ.property.1
  have hu (K : Set ℂ) (hK : IsCompact K) (hk : K ⊆ upper) :
      IsCompact (liftPoint S '' K) :=
    hK.image_of_continuousOn fun _ h => (lift_cont S (hk h)).continuousWithinAt
  apply (ProperlyDiscontinuousSMul.finite_disjoint_inter_image (Γ := Deck Γ)
    (hu K hK hk) (hu L hL hl)).subset
  rintro g ⟨_,⟨z,hz,rfl⟩,hz'⟩
  exact ⟨_,⟨_,mem_image_of_mem _ hz,(lift_move S g z).symm⟩,mem_image_of_mem _ hz'⟩

end Shore

end Physical.Holonomy.Goldman.Periods
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
