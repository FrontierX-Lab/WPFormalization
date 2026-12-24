import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanClosedTile
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPGenusTrace

/-! Compare the upstairs integral with one member of the actual stable fibre partition. -/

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
open Physical Physical.SmoothCurves Physical.Boundary
open Forget.Fibre Surface Weighted

variable {g n : ℕ} {hr : 2 < 2 * g + n}
    {C : StableMarkedCurveFamily (Spec (CommRingCat.of ℂ)) g n}
    (S : Forget.Fibre.System (Drop.forget hr) C)
    {G : Type} [Group G] {D : Set ℂ} {δ : G → ℂ → ℂ}
    {w : ℂ → ℝ} (h : Action D δ) (hw : Weight D δ w)
    (p : ℂ → Surface hr C)
    (he : ∀ z ∈ D, ∀ t ∈ D, p z = p t ↔ ∃ g : G, δ g z = t)
    (hf : ∀ z ∈ D, ∀ g l, δ g z = δ l z → g = l)
    (τ : Fin S.size → ℂ → ℝ)
    (hi : ∀ k, Integrable (fun z => S.weight k k z * τ k z))
    (F : ℂ → ℝ)


def surfaceWeight (k : Fin S.size) (y : ℂ) :=
  (S.disk k).cutoff (p y).point / S.total (p y).point

theorem surfaceWeight_sum (y : ℂ) : ∑ k, surfaceWeight S p k y = 1 := by
  simp only [surfaceWeight,← Finset.sum_div]
  exact div_self (S.total_pos (p y).ground).ne'

include h hw he hf hi in
theorem disk_compare (k : Fin S.size) (b : ℂ → ℂ)
    (hb : ∀ z ∈ tsupport (S.weight k k), DifferentiableAt ℝ b z ∧ b z ∈ D ∧
      p (b z) = parametrization hr (S.disk k) z)
    (ht : ∀ g z, z ∈ tsupport (S.weight k k) →
      |(fderiv ℝ (δ g ∘ b) z).det| * F (δ g (b z)) = τ k z) :
    Integrable (fun y => w y * F y * surfaceWeight S p k y) ∧
    (∫ y, w y * F y * surfaceWeight S p k y) = ∫ z, S.weight k k z * τ k z := by
  have hp (g : G) (z) (hz : z ∈ tsupport (S.weight k k)) :
      (p (δ g (b z))).point = (S.disk k).point z := by
    have hd := (hb z hz).2.1
    rw [← (he (b z) hd _ (h.inside g _ hd)).mpr ⟨g,rfl⟩,(hb z hz).2.2,param_point _ _
      (ball_subset_ball (S.disk k).small_lt.le (S.weight_inner k hz))]
  have hd (z) (hz : z ∈ tsupport (S.weight k k)) :
      z ∈ closedBall (0 : ℂ) (S.disk k).r :=
    ball_subset_closedBall (ball_subset_ball (S.disk k).small_lt.le (S.weight_inner k hz))
  refine tile h hw (S.weight_compact k) (fun z hz =>
    (notMem_tsupport_iff_eventuallyEq.mp hz).self_of_nhds) (hi k)
    (fun z hz => (hb z hz).1) (fun z hz => (hb z hz).2.1) ?_ ?_ ?_ ht
  · intro g l z hz t ht heq
    have h₁ := hp g z hz
    rw [heq,hp l t ht] at h₁
    obtain rfl := (S.disk k).inj (hd z hz) (hd t ht) h₁.symm
    exact ⟨hf _ (hb _ hz).2.1 g l heq,rfl⟩
  · intro g z hz
    rw [surfaceWeight,hp g z hz,S.weight_at _ _ (S.weight_inner k hz)]
  intro y hy hne
  obtain ⟨z,hz,hz'⟩ := (S.disk k).cutoff_support (div_ne_zero_iff.mp hne).1
  have h₀ := (S.disk k).half_small hz
  have hm : z ∈ tsupport (S.weight k k) := by
    apply subset_tsupport
    change S.weight k k z ≠ 0
    rw [S.weight_at _ _ h₀,hz']
    exact hne
  have heq : p (b z) = p y := by
    rw [(hb z hm).2.2]
    apply Surface.ext
    rw [param_point _ _ (ball_subset_ball (S.disk k).small_lt.le h₀),hz']
  obtain ⟨g,hg⟩ := (he _ (hb _ hm).2.1 y hy).mp heq
  exact ⟨g,z,hm,hg⟩

end Shore

end Physical.Holonomy.Goldman.Periods
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
