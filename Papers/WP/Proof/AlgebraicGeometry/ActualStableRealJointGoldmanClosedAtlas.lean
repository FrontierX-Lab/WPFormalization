import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanClosedDisk

/-! The finite fibre integral equals the single weighted upstairs integral. -/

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


include h hw he hf hi in
theorem atlas_compare
    (hb : ∀ k, ∃ b : ℂ → ℂ, ∀ z ∈ ball (0 : ℂ) (S.disk k).small.r,
      ContinuousAt b z ∧ b z ∈ D ∧ p (b z) = parametrization hr (S.disk k) z)
    (ht : ∀ k z, z ∈ ball (0 : ℂ) (S.disk k).small.r → ∀ b : ℂ → ℂ,
      ContinuousAt b z → b z ∈ D →
      (∀ᶠ y in 𝓝 z, p (b y) = parametrization hr (S.disk k) y) →
      DifferentiableAt ℝ b z ∧ |(fderiv ℝ b z).det| * F (b z) = τ k z) :
    (∑ k, ∫ z, S.weight k k z * τ k z) = ∫ y, w y * F y := by
  let f (k : Fin S.size) (y : ℂ) := w y * F y * surfaceWeight S p k y
  have hsum (k : Fin S.size) : Integrable (f k) ∧
      (∫ y, f k y) = ∫ z, S.weight k k z * τ k z := by
    obtain ⟨b,hb⟩ := hb k
    apply disk_compare S h hw p he hf τ hi F k b
    · intro z hz
      have hz' := S.weight_inner k hz
      have heq := (isOpen_ball.eventually_mem hz').mono (fun y hy => (hb y hy).2.2)
      exact ⟨(ht k z hz' b (hb z hz').1 (hb z hz').2.1 heq).1,(hb z hz').2⟩
    intro g z hz
    have hz' := S.weight_inner k hz
    have hD := (hb z hz').2.1
    refine (ht k z hz' (δ g ∘ b)
      ((h.smooth g _ hD).continuousAt.comp (hb z hz').1) (h.inside g _ hD) ?_).2
    filter_upwards [isOpen_ball.eventually_mem hz'] with y hy
    have h₀ := (hb y hy).2.1
    exact ((he _ h₀ _ (h.inside g _ h₀)).mpr ⟨g,rfl⟩).symm.trans (hb y hy).2.2
  calc
    _ = ∑ k, ∫ y, f k y := Finset.sum_congr rfl fun k _ => (hsum k).2.symm
    _ = ∫ y, ∑ k, f k y := (integral_finsetSum _ fun k _ => (hsum k).1).symm
    _ = _ := by simp only [f,← Finset.mul_sum,surfaceWeight_sum,mul_one]

end Shore

end Physical.Holonomy.Goldman.Periods
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
