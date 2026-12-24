import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSphereAnnulusScale

/-! The conformal annulus bound and one negative full twist force signed FN area. -/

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
local notation "h₃" => (of_decide_eq_true rfl : 2 < 2 * 0 + 3)
local notation "J₄" => SmoothCurves.rotation 1
local notation "B₃" => StableMarkedCurveFamily G₀ 0 3
local notation "S₀" => (Set.prod (Ioc (0 : ℝ) (1 / 2)) (Icc (0 : ℝ) 1))
local notation "A₁" => (Set.prod (Ioo (0 : ℝ) (1 / 2)) (Ioo (0 : ℝ) 1))

def polarArea (l t : A₀ → ℝ) (z : A₀) : ℝ :=
  fderiv ℝ l z (1, 0) * fderiv ℝ t z (0, 1) -
    fderiv ℝ l z (0, 1) * fderiv ℝ t z (1, 0)

theorem polar_normalize {l t : A₀ → ℝ} {z : A₀} (hp : 0 < l z)
    (hl : ContDiffAt ℝ 1 l z) (ht : ContDiffAt ℝ 1 t z) :
    polarArea l t z = l z * polarArea l (t / l) z := by
  have h₁ := (hl.differentiableAt one_ne_zero).hasFDerivAt
  have h₂ := ((ht.div hl hp.ne').differentiableAt one_ne_zero).hasFDerivAt
  have he : t =ᶠ[𝓝 z] (t / l) * l := by
    filter_upwards [hl.continuousAt.eventually_ne hp.ne'] with y hy
    exact (div_mul_cancel₀ (t y) hy).symm
  have hd := (he.fderiv_eq (𝕜 := ℝ)).trans (h₂.mul h₁).fderiv
  simp only [polarArea, hd, _root_.add_apply, _root_.smul_apply,
    smul_eq_mul, Pi.div_apply]
  ring

theorem polar_negative (l t : A₀ → ℝ)
    (h : ∀ z ∈ S₀, 0 < l z ∧ ContDiffAt ℝ 1 l z ∧ ContDiffAt ℝ 1 t z ∧
      l z ≤ annulusPeriod z.1 2)
    (he : ∀ r ∈ Ioc (0 : ℝ) (1 / 2),
      l (r, 1) = l (r, 0) ∧ t (r, 1) = t (r, 0) - l (r, 0)) :
    ∃ z ∈ A₁, polarArea l t z < 0 := by
  obtain ⟨d, hd, hb⟩ := outer_minimum (l := l) (fun z hz => ⟨(h z hz).1, (h z hz).2.1⟩)
  obtain ⟨a, ha, hc⟩ := inner_scale hd
  have hi : Icc a (1 / 2) ⊆ Ioc (0 : ℝ) (1 / 2) :=
    fun r hr => ⟨ha.1.trans_le hr.1, hr.2⟩
  obtain ⟨z, hz, hn⟩ := WP.Analysis.PlanarRegularity.Annulus.annulus_negative
    ha.2 hc l (t / l)
    (fun z hz => by
      obtain ⟨hp, hl, ht, _⟩ := h z ⟨hi hz.1, hz.2⟩
      exact ⟨hl, ht.div hl hp.ne'⟩)
    (fun r hr => by
      obtain ⟨h₁, h₂⟩ := he r (hi hr)
      have hp := (h (r, 0) ⟨hi hr, left_mem_Icc.mpr zero_le_one⟩).1
      exact ⟨h₁, by simp only [Pi.div_apply, h₁, h₂, sub_div, div_self hp.ne']⟩)
    (fun u hu => ⟨(h (a, u) ⟨⟨ha.1, ha.2.le⟩, hu⟩).2.2.2, hb u hu⟩)
  have hz' : z ∈ A₁ := ⟨⟨ha.1.trans hz.1.1, hz.1.2⟩, hz.2⟩
  obtain ⟨hp, hl, ht, _⟩ := h z ⟨Ioo_subset_Ioc_self hz'.1, Ioo_subset_Icc_self hz'.2⟩
  refine ⟨z, hz', ?_⟩
  rw [polar_normalize hp hl ht]
  exact mul_neg_of_pos_of_neg hp hn

end Sphere

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
