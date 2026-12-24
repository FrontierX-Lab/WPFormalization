import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicCoareaProduct
import Papers.WP.Proof.Geometry.ActualCallerWeakLift.WeakGradientOpenCover
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-! Localizing the cutoff product rule to the open weak-test domain.
Cusp cutoff lifts need no smooth extension through the real boundary of the
upper half-plane. -/

noncomputable section
set_option autoImplicit false

namespace WP.Spectral.RelativeGeodesic

open Set MeasureTheory Filter
open scoped _root_.Topology UpperHalfPlane MatrixGroups
open WP.V5.Stage1.FermiCollar WP.V5.Stage1.FermiCollar.ClassicalTargets
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.ConvexDomain

private lemma contDiff_mul_cutoff_supported {Ω : Set Plane} (hΩ : IsOpen Ω)
    {q η : Plane → ℝ} (hq : ContDiffOn ℝ (⊤ : ℕ∞) q Ω)
    (hη : ContDiff ℝ (⊤ : ℕ∞) η) (hsub : tsupport η ⊆ Ω) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x => q x * η x) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases hx : x ∈ Ω
  · exact (hq.contDiffAt (hΩ.mem_nhds hx)).mul hη.contDiffAt
  · have hs : x ∈ (tsupport η)ᶜ := fun h => hx (hsub h)
    have hzero : (fun p => q p * η p) =ᶠ[𝓝 x] (fun _ => (0 : ℝ)) := by
      filter_upwards [(isClosed_tsupport η).isOpen_compl.mem_nhds hs] with p hp
      have hz : η p = 0 := image_eq_zero_of_notMem_tsupport hp
      rw [hz, mul_zero]
    exact contDiffAt_const.congr_of_eventuallyEq hzero

/-- The weak product rule only needs smoothness inside the actual domain. -/
theorem weakGradient_mul_smooth_cutoff_on {Ω : Set Plane} (hΩ : IsOpen Ω)
    {f gx gy : Plane → ℂ} (hf : WeakGradientOn Ω f gx gy)
    (q : Plane → ℝ) (hq : ContDiffOn ℝ (⊤ : ℕ∞) q Ω) :
    WeakGradientOn Ω (fun p => f p * (q p : ℂ))
      (fun p => gx p * (q p : ℂ) + f p * (testX q p : ℂ))
      (fun p => gy p * (q p : ℂ) + f p * (testY q p : ℂ)) := by
  classical
  have hballs (x : Ω) : ∃ r : ℝ, 0 < r ∧ Metric.ball x.val r ⊆ Ω :=
    Metric.isOpen_iff.mp hΩ x.val x.property
  choose r hr hsub using hballs
  let η (x : Ω) : ContDiffBump x.val :=
    ⟨r x / 3, r x / 2, div_pos (hr x) (by norm_num), by linarith [hr x]⟩
  let V (x : Ω) := Metric.ball x.val (η x).rIn
  have hη (x : Ω) : tsupport (η x) ⊆ Ω := by
    rw [(η x).tsupport_eq]
    exact (Metric.closedBall_subset_ball (by change r x / 2 < r x; linarith [hr x])).trans (hsub x)
  have hV (x : Ω) : V x ⊆ Ω := by
    have hs := hη x
    rw [(η x).tsupport_eq] at hs
    exact Metric.ball_subset_closedBall.trans
      ((Metric.closedBall_subset_closedBall (η x).rIn_lt_rOut.le).trans hs)
  have hCover : (⋃ x : Ω, V x) = Ω := by
    apply subset_antisymm (iUnion_subset hV)
    intro x hx
    exact mem_iUnion.mpr ⟨⟨x, hx⟩, Metric.mem_ball_self (η ⟨x, hx⟩).rIn_pos⟩
  rw [← hCover]
  apply weakGradientOn_iUnion_open V (fun _ => Metric.isOpen_ball)
  intro x
  let q₀ : Plane → ℝ := fun p => q p * η x p
  have hq₀ : ContDiff ℝ (⊤ : ℕ∞) q₀ :=
    contDiff_mul_cutoff_supported hΩ hq (η x).contDiff (hη x)
  have heq {p : Plane} (hp : p ∈ V x) : q₀ =ᶠ[𝓝 p] q := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hp] with y hy
    change q y * η x y = q y
    rw [(η x).one_of_mem_closedBall (Metric.ball_subset_closedBall hy), mul_one]
  have h := weakGradient_mul_smooth_cutoff Metric.isOpen_ball
    (weakGradientOn_mono (hV x) hf) q₀ hq₀
  have h' := weakGradientOn_congr Metric.isOpen_ball.measurableSet h
    (fun _ hp => congrArg (fun c : ℝ => f _ * (c : ℂ)) (heq hp).eq_of_nhds)
  apply weakGradientOn_congr_gradient_ae h'
  · filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with p hp
    simp only [(heq hp).eq_of_nhds, testX, (heq hp).fderiv_eq (𝕜 := ℝ)]
  · filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with p hp
    simp only [(heq hp).eq_of_nhds, testY, (heq hp).fderiv_eq (𝕜 := ℝ)]

end WP.Spectral.RelativeGeodesic
