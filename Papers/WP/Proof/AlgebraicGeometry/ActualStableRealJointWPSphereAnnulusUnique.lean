import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSphereAnnulusCuff

/-! Comparison of signed area in different markings, without an immersion assumption. -/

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

theorem polar_unique {q q' : A₀ → X₄} {z : ℝ × ℝ}
    (h : ∀ᶠ w in 𝓝 z, ContDiffAt ℝ 1 (coords (Fᵢ) ∘ q) w ∧
      ContDiffAt ℝ 1 (coords (Fᵢ) ∘ q') w ∧
      forgetMarking P₄ 0 (q w) = forgetMarking P₄ 0 (q' w)) :
    polarArea (polarLength q) (polarTwist q) z =
      polarArea (polarLength q') (polarTwist q') z := by
  rw [← polar_section h.self_of_nhds.1, ← polar_section h.self_of_nhds.2.1]
  apply single_cuff_unique (F₄) (by decide)
  have hh : Tendsto (polarCenter z) (𝓝 0) (𝓝 z) := by
    simpa only [polar_center] using (polar_regular z).continuous.continuousAt
      (x := (0 : V)) |>.tendsto
  filter_upwards [hh.eventually h] with v hv
  have hd := (polar_regular z).contDiffAt (x := v)
  exact ⟨(single_represented_iff (F₄) rfl).mpr (hv.1.comp v hd),
    (single_represented_iff (F₄) rfl).mpr (hv.2.1.comp v hd), hv.2.2⟩

theorem polar_match {q : A₀ → X₄} {f : A₀ → V} {z : ℝ × ℝ}
    (hx : f z ∈ smoothOpen h₄ i) (hf : ContDiffAt ℝ 1 f z)
    (h : ∀ᶠ w in 𝓝 z, ContDiffAt ℝ 1 (coords (Fᵢ) ∘ q) w ∧
      ∃ h, (genusZero_moduli h₄).proj (Y₀(f w)) h = forgetMarking P₄ 0 (q w)) :
    polarArea (polarLength q) (polarTwist q) z =
      cuffPairing (Fᵢ) (localSection i (f z) hx) (f z)
        (fderiv ℝ f z (1, 0)) (fderiv ℝ f z (0, 1)) := by
  have hs := local_section i _ hx
  rw [← polar_pull hs.self_of_nhds.1 hf]
  apply polar_unique
  filter_upwards [hf.continuousAt.eventually hs, h, hf.eventually (by simp)] with w hw ht hg
  obtain ⟨_, he⟩ := hw.2
  obtain ⟨_, he'⟩ := ht.2
  exact ⟨ht.1, (intrinsic_regular (F₄) hw.1).comp w hg, he'.symm.trans he⟩

end Sphere

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
