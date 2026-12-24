import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanClosedWeight

/-! Normalize a compact cutoff and average smooth local functions over a proper action. -/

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
namespace Weighted

variable {G : Type} [Group G] {D : Set ℂ} {δ : G → ℂ → ℂ}


structure Weight (D : Set ℂ) (δ : G → ℂ → ℂ) (b : ℂ → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ b
  compact : HasCompactSupport b
  inside : tsupport b ⊆ D
  total : ∀ z ∈ D, (∑ᶠ g, b (δ g z)) = 1

variable (h : Action D δ) {b : ℂ → ℝ} (hk : HasCompactSupport b) (hd : tsupport b ⊆ D)

include h hk hd in
theorem Action.sum_smooth (hb : ContDiff ℝ ∞ b)
    (k : G → ℂ → ℝ) (hc : ∀ g z, z ∈ D → ContDiffAt ℝ ∞ (k g) z)
    (z : ℂ) (hz : z ∈ D) :
    ContDiffAt ℝ ∞ (fun y => ∑ᶠ g, b (δ g y) * k g y) z := by
  obtain ⟨S,hS⟩ := h.finite_near hk hd hz
  have hs : ContDiffAt ℝ ∞ (fun y => ∑ g ∈ S, b (δ g y) * k g y) z :=
    ContDiffAt.sum fun g _ => (hb.contDiffAt.comp z (h.smooth g z hz)).mul (hc g z hz)
  apply hs.congr_of_eventuallyEq
  filter_upwards [hS] with y hy
  apply finsum_eq_sum_of_support_subset
  intro g hg
  exact hy g (subset_tsupport _ (left_ne_zero_of_mul hg))

include h hk hd in
theorem Action.normalize (hb : ContDiff ℝ ∞ b) (hn : ∀ z, 0 ≤ b z)
    (hp : ∀ z ∈ D, ∃ g, 0 < b (δ g z)) :
    ∃ w : ℂ → ℝ, Weight D δ w ∧ tsupport w ⊆ tsupport b := by
  let M (z : ℂ) := ∑ᶠ g, b (δ g z)
  have hm (z : ℂ) (hz : z ∈ D) : ContDiffAt ℝ ∞ M z := by
    simpa only [mul_one] using h.sum_smooth hk hd hb (fun _ _ => 1)
      (fun _ _ _ => contDiffAt_const) z hz
  have he (g : G) (z : ℂ) (hz : z ∈ D) : M (δ g z) = M z := by
    have h₀ := finsum_comp_equiv (Equiv.mulRight g) (f := fun a => b (δ a z))
    change (∑ᶠ i : G, b (δ (i*g) z)) = M z at h₀
    simpa only [M,h.mul _ _ z hz] using h₀
  have hpos (z : ℂ) (hz : z ∈ D) : 0 < M z := by
    obtain ⟨S,hS⟩ := h.finite_near hk hd hz
    obtain ⟨g,hg⟩ := hp _ hz
    have hs : support (fun a => b (δ a z)) ⊆ S :=
      fun i hi => hS.self_of_nhds i (subset_tsupport b hi)
    unfold M
    rw [finsum_eq_sum_of_support_subset _ hs]
    exact Finset.sum_pos' (fun i _ => hn _) ⟨g,hs hg.ne',hg⟩
  let w := b / M
  have ht : tsupport w ⊆ tsupport b := by
    apply closure_mono
    intro x hx heq
    exact hx (by change b x / M x = 0; rw [show b x = 0 from heq,zero_div])
  refine ⟨w,⟨?_,IsCompact.of_isClosed_subset hk (isClosed_tsupport w) ht,
    ht.trans hd,fun z hz => ?_⟩,ht⟩
  · apply contDiff_iff_contDiffAt.mpr
    intro z
    by_cases hz : z ∈ D
    · exact hb.contDiffAt.div (hm z hz) (hpos z hz).ne'
    exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
      (notMem_tsupport_iff_eventuallyEq.mp (fun h => hz (hd (ht h))))
  obtain ⟨S,hS⟩ := h.finite_near hk hd hz
  have hs : support (fun a => b (δ a z)) ⊆ S :=
    fun i hi => hS.self_of_nhds i (subset_tsupport b hi)
  have hw : support (fun a => w (δ a z)) ⊆ S :=
    fun i hi => hS.self_of_nhds i (ht (subset_tsupport w hi))
  rw [finsum_eq_sum_of_support_subset _ hw]
  simp only [w,Pi.div_apply,he _ z hz,← Finset.sum_div]
  rw [← finsum_eq_sum_of_support_subset _ hs]
  exact div_self (hpos z hz).ne'

end Weighted
end Shore

end Physical.Holonomy.Goldman.Periods
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
