import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPBrodyJet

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

variable {I : Type} {L : Filter I}
theorem disk_cauchy {X : Scheme.{0}} {D : I → ℂ → Point X} {x : Point X}
    (hc : Converges (fun t : I × ℂ => D t.1 t.2) (L ×ˢ 𝓝 0) x)
    (hd : ∀ᶠ i in L, ∀ z ∈ ball (0 : ℂ) 2, Plot (D i) z)
    {W : X.Opens} (hx : x (IsLocalRing.closedPoint ℂ) ∈ W) (v : Γ(X,W)) :
    ∃ K : ℝ, ∀ᶠ i in L, ∃ a : ℂ → ℂ, ‖deriv a 0‖ ^ 2 ≤ K ∧
      ∀ᶠ z in 𝓝 0, ∃ h : ⊤ ≤ D i z ⁻¹ᵁ W, ε (D i z) W h v = a z := by
  have hW : Set.range x ⊆ Set.range W.ι := by
    rw [W.range_ι]
    rintro _ ⟨z,rfl⟩
    rw [Subsingleton.elim z (IsLocalRing.closedPoint ℂ)]
    exact hx
  let y := IsOpenImmersion.lift W.ι x hW
  obtain ⟨b,hb,he⟩ := hc.lift W.ι (show y ≫ W.ι = x from IsOpenImmersion.lift_fac _ _ _)
  let u := W.topIso.inv v
  let R := ‖complexPointEval y u‖ + 1
  have hn := (hb u).norm.eventually
    (gt_mem_nhds (show ‖complexPointEval y u‖ < R by unfold R; linarith))
  obtain ⟨s,hs,t,ht,h⟩ := eventually_prod_iff.mp (he.and hn)
  obtain ⟨r,hr,hr'⟩ := Metric.mem_nhds_iff.mp
    (ht.and (ball_mem_nhds (0 : ℂ) (by norm_num : (0 : ℝ) < 2)))
  have hpos : 0 < r / 2 := by positivity
  refine ⟨(R / (r / 2)) ^ 2,?_⟩
  filter_upwards [hs,hd] with i hi hd'
  let a (z : ℂ) := complexPointEval (b (i,z)) u
  have he' (z : ℂ) (hz : z ∈ ball (0 : ℂ) r) := h hi (hr' hz).1
  refine ⟨a,?_,?_⟩
  · have ha : DifferentiableOn ℂ a (ball 0 r) := by
      intro z hz
      have hb' : AnalyticPoints (fun w => b (i,w)) z :=
        (hd' z (hr' hz).2).restrict_chart W.ι _
          ((isOpen_ball.eventually_mem hz).mono fun w hw => (he' w hw).1)
      exact (hb'.self_of_nhds u).differentiableAt.differentiableWithinAt
    have hm : closedBall (0 : ℂ) (r / 2) ⊆ ball 0 r :=
      closedBall_subset_ball (by linarith)
    apply pow_le_pow_left₀ (norm_nonneg _)
    exact Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hpos
      (ha.diffContOnCl_ball hm) (fun z hz => (he' z (hm (sphere_subset_closedBall hz))).2.le)
  · filter_upwards [ball_mem_nhds (0 : ℂ) hr] with z hz
    have hi' : b (i,z) ≫ W.ι = D i z := (he' z hz).1
    have hw : ⊤ ≤ D i z ⁻¹ᵁ W := by
      rw [← hi']
      exact fun w _ => (b (i,z) w).property
    refine ⟨hw,?_⟩
    rw [actualMarkedOpenEvaluation_factorization _ _ hw (b (i,z)) hi']
    rfl

end Surface.Variation
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
