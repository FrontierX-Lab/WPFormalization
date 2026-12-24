import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSphereAnnulusModuli
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSphereMarkedFamily

/-! An actual negative original chart from a marked meridian family. -/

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
namespace Sphere

local notation "𝔻₀" => Metric.ball (0 : ℂ) 1

open WP.V5.GenuineChildCut WP.V5.Local.BorderedWP WP.V5.Local.WPSource
open WP.Geometry.Cohomology Physical Pieces
local notation "h₄" => (of_decide_eq_true rfl : 2 < 2 * 0 + 4)
local notation "V" => RealModel (WP.dimension 0 4)
local notation "c₀" => complexify (WP.dimension 0 4)
variable (i : Index (families h₄))
local notation "Y₀" u:max => Pieces.curve (domains h₄) i (c₀ u)


local notation "R₄" => actualWPReference 0 4 h₄
local notation "P₄" => actualWPPeripheral 0 4 h₄
local notation "Raw" => MarkedRepresentation P₄ 0
local notation "SL₂" => SL(2, ℝ)

open Physical.Holonomy Physical.Holonomy.Goldman Physical.Holonomy.Goldman.Periods
open Origin WP.V5.Local.BorderedSource WP.V5.BoundaryRelabelProposal WP.V5.Local.Statements
local notation "F₄" => actualWPStableFN 0 4 h₄ 0 (fun _ => le_rfl)
local notation "X₄" => MarkedClass P₄ 0
local notation "C₄" => actualBorderedInversePrecompositionAction P₄ 0
  (actualGeometricMarkingGroup P₄)

open SmoothCurves Leading.Fixed Leading.Fixed.Full
local notation "D₄" => actualWPPants 0 4 h₄
local notation "e₄" => horizontal 1
local notation "r₄" => SmoothCurves.rotation 1 (horizontal 1)


open WP.Topology.PlanarJordanBridge
open scoped Real
local notation "A₀" => ℝ × ℝ
local notation "Fᵢ" => intrinsicFN (F₄)
local notation "Y" => Model (WP.dimension 0 4)
local notation "h₃" => (of_decide_eq_true rfl : 2 < 2 * 0 + 3)
local notation "J₄" => SmoothCurves.rotation 1
local notation "B₃" => StableMarkedCurveFamily G₀ 0 3
local notation "S₀" => (Set.prod (Ioc (0 : ℝ) (1 / 2)) (Icc (0 : ℝ) 1))
local notation "A₁" => (Set.prod (Ioo (0 : ℝ) (1 / 2)) (Ioo (0 : ℝ) 1))


variable (B : B₃) [Smooth B.prestable.projection] (e : Equiv.Perm (Fin 3))
local notation "M₃" => Surface h₃ B
local notation "D₀" => domains h₄

theorem negative_marked
    (q : A₀ → Raw)
    (hq : ∀ z ∈ S₀, ContDiffAt ℝ 1 (coords (Fᵢ) ∘ toMarkedClass ∘ q) z ∧
      polarLength (toMarkedClass ∘ q) z ≤ annulusPeriod z.1 2 ∧
      ∃ H : M₃ ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ CompleteSurface (markedImage (q z)),
        (∀ j : Fin 3, H (loc h₃ B false (![0, polarPoint z, 2] (e j))) =
          markedCentre (q z) j.castSucc) ∧
        H (loc h₃ B true 0) = markedCentre (q z) (Fin.last 3))
    (he : ∀ r ∈ Ioc (0 : ℝ) (1 / 2),
      let l := polarLength (toMarkedClass ∘ q)
      let t := polarTwist (toMarkedClass ∘ q)
      l (r, 1) = l (r, 0) ∧ t (r, 1) = t (r, 0) - l (r, 0)) :
    ∃ (i : Index (families h₄)) (x : V), x ∈ smoothOpen h₄ i ∧ intrinsic i x ![e₄, r₄] < 0 := by
  let m := BorderedWP.toMarkedClass ∘ q
  have h (z) (hz : z ∈ S₀) :
      0 < polarLength m z ∧ ContDiffAt ℝ 1 (polarLength m) z ∧
      ContDiffAt ℝ 1 (polarTwist m) z ∧ polarLength m z ≤ annulusPeriod z.1 2 := by
    obtain ⟨hl, ht⟩ := (smooth_parameters (Fᵢ) (hq z hz).1).2 (0 : Fin 1)
    exact ⟨(((F₄).chart (m z)).property (0 : Fin 1)).trans_eq (chart_length (F₄) _ _),
      hl, ht, (hq z hz).2.1⟩
  obtain ⟨z, hz, hn⟩ := polar_negative _ _ h he
  have hp : 0 < ‖polarPoint z‖ := hz.1.1.trans_eq (polar_radius hz.1.1).symm
  have hu : ‖polarPoint z‖ < 1 := (polar_radius hz.1.1).trans_lt (hz.1.2.trans (by norm_num))
  obtain ⟨i, y, hy, hh⟩ := marked_circle_family B e (polarPoint z) hp hu
  obtain ⟨_, hv, _⟩ := hh.self_of_nhds
  have hx : chartMotion y z ∈ smoothOpen h₄ i := hv
  refine ⟨i, _, hx, polar_intrinsic i hz.1.1 hy hx ?_ hn⟩
  filter_upwards [polar_smooth.continuous.continuousAt.eventually hh,
    (isOpen_Ioo.prod isOpen_Ioo).eventually_mem hz] with w hw hw'
  obtain ⟨hc, _, K, hk, hk'⟩ := hw
  obtain ⟨h₁, _, H, h₂, h₃'⟩ := hq w ⟨Ioo_subset_Ioc_self hw'.1, Ioo_subset_Icc_self hw'.2⟩
  refine ⟨h₁, ?_⟩
  have hwp : (c₀) (chartMotion y w) = y (polarPoint w) := (c₀).apply_symm_apply _
  rw [hwp]
  exact polar_moduli i B e _ (q w) K hk hk' H h₂ h₃'

end Sphere

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
