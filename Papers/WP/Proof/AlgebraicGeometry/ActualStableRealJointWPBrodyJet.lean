import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPBrodySheetArc

/-! Read the hyperbolic metric using a local lift of the original frame. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter Metric Set IsManifold
open scoped Manifold ContDiff Topology UpperHalfPlane MatrixGroups
open WP.Geometry.Prestable WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
namespace Surface.Variation

open ComplexEtale ComplexEtale.Forget ComplexEtale.Forget.Fibre
open Physical.Holonomy.Goldman.Periods Physical.Holonomy.Goldman.Periods.Filling
open Physical.Holonomy.Goldman.Periods.Filling.Developing
open WP.Analysis.PlanarRegularity WP.Analysis.PlanarRegularity.Beltrami
open WP.V5.GenuineChildCut WP.V5.Local.BorderedWP WP.V5.Local.WPSource
open WP.V5.Local WP.V5.Local.Representation
open WP.V5.Local.ConformalWitness.FilledComplex WP.V5.Local.ConformalWitness.CuspDiskFamily
open Collision (stable_succ dimension_succ)

local notation "K₀" => Spec (CommRingCat.of ℂ)
variable {g n : ℕ} (hr : 2 < 2 * g + n)
local notation "h₊" => stable_succ hr
local notation "𝔻₀" => ball (0 : ℂ) 1
local notation "P₁" => actualWPPeripheral g n hr
local notation "SL₂" => SL(2, ℝ)


open WP.Geometry.SectionConormal WP.Geometry.SectionConormal.Comparison
open Deligne Deligne.Sections
open WP.Geometry.IntrinsicConormalMatching.Coherence
open Deligne.Retained Deligne.Retained.Valuation
open MarkDisk Brody

variable {B : Scheme.{0}} (F : StableMarkedCurveFamily B g (n + 1))
    (r : unit B ≅ markedCotangent F 0)
local notation "σ" => F.prestable.marks 0
local notation "ε" => actualMarkedOpenEvaluation
local notation "π₀" => F.prestable.projection

variable (p : Point B) [Smooth (cartesianStableFamily F p).prestable.projection]
local notation "G" => cartesianStableFamily F p
local notation "f₀" => pullback.fst (π₀) p
local notation "l₀" => fibreFrame p r
local notation "e₀" => Iso.hom (Scheme.ΓSpecIso (CommRingCat.of ℂ))
local notation "half" => Brody.expand 0 (1 / 2)

set_option maxHeartbeats 700000 in
-- Read the ideal section on the pulled-back disk before applying the chain rule.
theorem read_weight (U : UniformizesCurves hr) {W : F.prestable.curve.Opens}
    (v : Γ(ideal (σ),W)) (hv : MarkDisk.coefficient F r v = 1)
    {a : ℂ → ℂ} (ha : ∀ᶠ z in 𝓝 0, ∃ h : ⊤ ≤ centralDisk hr F p z ⁻¹ᵁ W,
      ε (centralDisk hr F p z) W h ((inclusion (σ)).app W v) = a z) :
    cotangentWeight hr U (F := G) (l₀) = ‖deriv a 0‖ ^ 2 := by
  let A := atMarkDisc hr (G)
  have hp : ⊤ ≤ p ⁻¹ᵁ ((σ) ⁻¹ᵁ W) := by
    have h := ha.self_of_nhds.choose
    rw [(central_cover hr F p).1] at h
    exact h
  have hW : (G).prestable.marks 0 ⁻¹ᵁ ((f₀) ⁻¹ᵁ W) = ⊤ := by
    rw [← Scheme.Hom.comp_preimage,show (G).prestable.marks 0 ≫ (f₀) = p ≫ (σ) from
      cartesianMarks_fst F.prestable.projection p F.prestable.marks F.prestable.section_eq 0]
    exact top_unique hp
  obtain ⟨c,hc⟩ := Retained.Chart.inside (G) 0 ((f₀) ⁻¹ᵁ W) hW
  obtain ⟨t,ht,ht₀,ht',he⟩ := sheet_arc hr (G) A
  let s := (f₀).appLE W c.U.val hc ((inclusion (σ)).app W v)
  have h₀ := mem_closedBall_self (x := (0 : ℂ)) A.D.pos.le
  have hh := ht.continuousAt.tendsto
  rw [ht₀] at hh
  have hg : A.D.readOn s ∘ t =ᶠ[𝓝 0] a := by
    filter_upwards [ha,he,hh.eventually (A.D.on_open h₀ (A.inside c))] with z hz he' hm
    have h : A.D.point (t z) ≫ (f₀) = centralDisk hr F p z := by
      rw [he']
      rfl
    rw [← h] at hz
    obtain ⟨h',hz'⟩ := hz
    rw [Function.comp_apply,A.D.readOn_eq _ hm]
    refine Eq.trans ?_ hz'
    exact congrArg (e₀) (ConcreteCategory.congr_hom
      ((A.D.point (t z)).appLE_comp_appLE (f₀) W c.U.val ⊤ hc hm) ((inclusion (σ)).app W v))
  have hd : DifferentiableAt ℂ (A.D.readOn s) (t 0) := by
    rw [ht₀]
    exact (A.D.analytic_readOn s h₀ (A.inside c)).differentiableAt
  rw [sheet_weight hr (G) U (l₀) A c ht ht₀ ht' he,← hg.deriv_eq,
    deriv_comp 0 hd ht.differentiableAt,ht₀]
  unfold s
  rw [coefficient_jet F r v p hp A c hc,hv,map_one,one_mul]

end Surface.Variation
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
