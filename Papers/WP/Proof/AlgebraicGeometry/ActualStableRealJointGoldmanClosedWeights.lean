import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanClosedGreen
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanClosedNormalize

/-! Reindex the averaging sum and differentiate near the compact test support. -/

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


open Pieces.Moving Plane Physical.Liouville.Puncture

variable (h : Action D δ) {w : ℂ → ℝ} (hw : Weight D δ w)

include h in
theorem Action.inv (g : G) (z : ℂ) (hz : z ∈ D) : δ g⁻¹ (δ g z) = z := by
  rw [← h.mul _ _ _ hz, inv_mul_cancel, h.unit _ hz]

include h in
theorem Action.injective (g : G) : InjOn (δ g) D := by
  intro z hz y hy he
  rw [← h.inv g z hz, he, h.inv g y hy]

include h in
theorem Action.image (g : G) : δ g '' D = D := by
  refine Subset.antisymm (image_subset_iff.mpr fun z hz => h.inside g z hz) fun z hz => ?_
  exact ⟨_,h.inside g⁻¹ z hz,by rw [← h.mul _ _ _ hz,mul_inv_cancel,h.unit _ hz]⟩

include h hw in
theorem Action.sums (K : Set ℂ) (hk : IsCompact K) (hd : K ⊆ D) :
    ∃ S : Finset G, ∀ z ∈ K, ∀ᶠ y in 𝓝 z,
      (∑ g ∈ S, w (δ g y)) = 1 ∧ (∑ g ∈ S, w (δ g⁻¹ y)) = 1 := by
  classical
  obtain ⟨L,hL,hl,hl'⟩ : ∃ L : Set ℂ, IsCompact L ∧ L ⊆ D ∧ K ⊆ _root_.interior L := by
    choose r hr hB using fun x : K =>
      nhds_basis_closedBall.mem_iff.mp (h.openSet.mem_nhds (hd x.property))
    obtain ⟨s,hs⟩ := hk.elim_finite_subcover (fun x : K => ball (x : ℂ) (r x))
      (fun _ => isOpen_ball) (fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩,mem_ball_self (hr _)⟩)
    refine ⟨⋃ x ∈ s, closedBall (x : ℂ) (r x),
      s.finite_toSet.isCompact_biUnion (fun _ _ => isCompact_closedBall _ _),
      iUnion₂_subset (fun x _ => hB x),hs.trans ?_⟩
    exact interior_maximal (iUnion₂_mono fun _ _ => ball_subset_closedBall)
      (isOpen_biUnion fun _ _ => isOpen_ball)
  let A := h.proper _ _ hL hl hw.compact hw.inside
  let B := h.proper _ _ hw.compact hw.inside hL hl
  refine ⟨A.toFinset ∪ B.toFinset,fun z hz => ?_⟩
  filter_upwards [mem_interior_iff_mem_nhds.mp (hl' hz)] with y hy
  constructor
  · rw [← hw.total y (hl hy)]
    exact (finsum_eq_sum_of_support_subset _ (fun g hg =>
      Finset.mem_union_left _ (A.mem_toFinset.mpr
        ⟨_,mem_image_of_mem _ hy,subset_tsupport w hg⟩))).symm
  · rw [← hw.total y (hl hy), ← finsum_comp_equiv (Equiv.inv G)]
    apply Eq.symm
    apply finsum_eq_sum_of_support_subset
    intro g hg
    exact Finset.mem_union_right _ (B.mem_toFinset.mpr
      ⟨y,⟨δ g⁻¹ y,subset_tsupport w hg,
        by rw [← h.mul _ _ _ (hl hy),mul_inv_cancel,h.unit _ (hl hy)]⟩,hy⟩)

include h hw in
theorem Action.exterior_sum {S : Finset G} (b : ℂ → ℂ →L[ℝ] ℝ) {z : ℂ} (hz : z ∈ D)
    (he : ∀ᶠ y in 𝓝 z, (∑ g ∈ S, w (δ g y)) = 1) :
    ∑ g ∈ S, exterior (w ∘ δ g) b z = 0 := by
  have hu : (∑ g ∈ S, w ∘ δ g) =ᶠ[𝓝 z] fun _ => (1 : ℝ) := by
    simpa [EventuallyEq] using he
  have ha (g : G) (_ : g ∈ S) : DifferentiableAt ℝ (w ∘ δ g) z :=
    (hw.smooth.differentiable (by simp) _).comp z
      ((h.smooth g z hz).differentiableAt (by simp))
  have hd := hu.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_sum ha] at hd
  have hv (v : ℂ) : ∑ g ∈ S, dir v (w ∘ δ g) z = 0 := by
    simpa [dir] using congrArg (fun L : ℂ →L[ℝ] ℝ => L v) hd
  simp only [exterior, Finset.sum_sub_distrib, ← Finset.sum_mul, hv, zero_mul, sub_zero]

end Weighted
end Shore

end Physical.Holonomy.Goldman.Periods
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
