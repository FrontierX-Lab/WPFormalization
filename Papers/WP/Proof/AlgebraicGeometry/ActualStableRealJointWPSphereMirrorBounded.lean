import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSphereMirrorClass
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanWeakCurrent
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSphereFibreClass

/-! Bounded cusp potentials with the sign fixed by geometric reflection. -/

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

open WP.V5.Local.ConformalWitness.ScreenedFiniteCap
open Physical.Holonomy.Goldman.Periods.Reflection
local notation "I₄" => Index (families h₄)
local notation "H₄" => Identification 0 (C₄)
local notation "Φ" => sectionFN (F₄) (zero_is_section (Fᵢ))

open Physical.Liouville

theorem mirror_coefficient {x : V} (hx : x ∈ smoothOpen h₄ i) (N : Scalar h₄ 0)
    (he : leviCoefficient (N.value i) x = -intrinsic i x ![e₄, r₄])
    (v w : V) : N.levi i x v w = -intrinsic i x ![v, w] := by
  let q := localSection i x hx
  let B := leviDual N i hx
  let A := fun t => -cuffFunctional (Fᵢ) q x t
  have hs (s t : V) : B s t = -B t s := by
    change N.levi i x s t = -N.levi i x t s
    unfold Scalar.levi
    ring
  have ht (s t : V) : A s t = -A t s := by
    change -cuffPairing (Fᵢ) q x s t = - -cuffPairing (Fᵢ) q x t s
    rw [cuff_skew]
  have ha (s t : V) : intrinsic i x ![s, t] = cuffPairing (Fᵢ) q x s t :=
    (intrinsic_near i x hx).self_of_nhds s t
  rw [ha] at he ⊢
  exact line_skew_unique (by decide) B A hs ht ((levi_coefficient (N := N) hx).trans he) v w

variable (J : Identification 0 (actualBorderedInversePrecompositionAction
    (actualWPPeripheral 0 4 h₄) 0 (actualGeometricMarkingGroup (actualWPPeripheral 0 4 h₄))))
  (e : MulAut (Deck (actualWPReference 0 4 h₄).val))
  (κ : MarkedRepresentation (actualWPPeripheral 0 4 h₄) 0 →
    MarkedRepresentation (actualWPPeripheral 0 4 h₄) 0)
  (he : ∀ j, IsConj ((P₄).generator j) (e ((P₄).generator j)) ∨
    IsConj ((P₄).generator j)⁻¹ (e ((P₄).generator j)))
  (hk : ∀ (u : Raw) a, (κ u).val.hom a = reflectingPSL (u.val.hom (e a)))
  (hj : ∀ (Z : Physical.Object 0 4) (h : Smooth Z.prestable.projection) (u : Raw),
    UniformizedBy h₄ Z u → J.proj Z h = toModuli (κ u))

include he hk hj

theorem mirror_bounded {f : I₄ → V → ℝ} (hf : InvariantDifference h₄ 0 f)
    (hs : ∀ j, ∀ x ∈ smoothOpen h₄ j, ContDiffAt ℝ ∞ (f j) x)
    (hp : ∀ j, ∀ x ∈ smoothOpen h₄ j, 0 ≤ leviCoefficient (f j) x)
    (hc : ∀ j, ∀ x ∈ smoothOpen h₄ j, leviCoefficient (f j) x = -intrinsic j x ![e₄, r₄])
    (hb : ∀ j, ∀ p ∈ (charts h₄).C.chart j, p ∉ smoothOpen h₄ j →
      ∃ B : ℝ, ∀ᶠ x in 𝓝 p, x ∈ smoothOpen h₄ j → ‖f j x‖ ≤ B) :
    HasCuffClass h₄ (cohomologyData 0 4) := by
  rw [cohomologyData_stable h₄]
  apply stableData_cuff_class
  let N := scalarFromDifference hf hs
  let U := N.metrics.connections.potential 0
  refine ⟨_, zero_is_section (Fᵢ), J, fun j => extDeriv (U.form j), ?_,
    weak_bounded_current (by decide) N hp hb⟩
  intro j x hx
  obtain ⟨m, hm, hu, h⟩ := mirror_pullback J e κ he hk hj j x hx
  refine ⟨m, hm, hu, fun b => ?_⟩
  filter_upwards [h b, (smooth_open h₄ j).eventually_mem hx] with z hz hz' v w
  rw [show U = N.metrics.connections.potential 0 from rfl, N.metrics.connections.derivative 0 j hz']
  exact (N.curvature_apply j hz' v w).trans
    ((mirror_coefficient j hz' N (hc j z hz') v w).trans (hz v w))


open Forget Forget.Descent Pieces Pieces.Moving
open Collision.FibrePatch Forget.Fibre.System
open Drop Physical.Boundary

variable (μ : SourceMetric h₄) {W : NormalWindows (frames h₄)} (hW : AdaptedWindows W)
local notation "v₄" => interiorValue μ fourMetric hW

theorem mirror_four_class
    (hs : ∀ j, ∀ x ∈ smoothOpen h₄ j, ContDiffAt ℝ ∞ (v₄ j) x)
    (hp : ∀ j, ∀ x ∈ smoothOpen h₄ j, 0 ≤ leviCoefficient (v₄ j) x)
    (hc : ∀ j, ∀ x ∈ smoothOpen h₄ j, leviCoefficient (v₄ j) x = -intrinsic j x ![e₄, r₄])
    (hb : ∀ j, ∀ p ∈ (charts h₄).C.chart j, p ∉ smoothOpen h₄ j →
      ∃ B : ℝ, ∀ᶠ x in 𝓝 p, x ∈ smoothOpen h₄ j → ‖v₄ j x‖ ≤ B) :
    HasCuffClass h₄ (cohomologyData 0 4) :=
  mirror_bounded J e κ he hk hj (four_invariant μ hW) hs hp hc hb

end Sphere

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
