import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanClosedFrame
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanClosedPrimitive

/-! The trace integral on a closed surface is the oriented difference of its chamber primitives. -/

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
open Pieces.Moving Plane Physical.Liouville.Puncture Weighted

variable {R T : CofiniteSurfaceGroup} {n : ℕ} {P : PeripheralSystem R.val n}
  {L : Fin n → ℝ} (ρ : BorderedWP.MarkedRepresentation P L)
  (U V : Deck R.val → Mat)
  (m : Deck T.val ≃* Deck R.val)
local notation "Word" => Deck T.val
local notation "pullCup" => fun a b => cup ρ U V (m a) (m b)

variable {D : Set ℂ} {δ : Deck T.val → ℂ → ℂ} {w : ℂ → ℝ}
  (h : Weighted.Action D δ) (hw : Weighted.Weight D δ w)
  (F H : ℂ → Mat)
  (hF : ∀ z ∈ D, ContDiffAt ℝ ∞ F z)
  (hH : ∀ z ∈ D, ContDiffAt ℝ ∞ H z)
  (hU : ∀ (a : Deck T.val) z, z ∈ D →
    F (δ a z) = U (m a) + act (ρ.val.hom (m a)) (F z))
  (hV : ∀ (a : Deck T.val) z, z ∈ D →
    H (δ a z) = V (m a) + act (ρ.val.hom (m a)) (H z))


set_option maxHeartbeats 950000 in
-- Differentiate the chamber primitives, average and evaluate the one surviving wall.
include h hw hF hH hU hV in
theorem trace_stokes (hu : Cocycle ρ U) (hv : Cocycle ρ V)
    (ha : ∀ g z, z ∈ D → DifferentiableAt ℂ (δ g) z)
    (hi : ∀ z ∈ D, 0 < z.im) (hm : ∀ t, Weighted.line t ∈ D)
    (a : Word) {τ : ℝ} (ht : 0 < τ)
    (hτ : ∀ i : ℤ, ∀ t : ℝ, δ (a ^ i) (Weighted.line t) = Weighted.line (t + i • τ))
    (hp : ∀ g t, δ g (Weighted.line t) ∈ tsupport w → ∃ i : ℤ, a ^ i = g)
    (A B : Set ℍ) (C : ℂ → Set ℍ)
    (hA : a • A = A) (hB : a • B = B)
    (hs : ∀ z ∈ tsupport w, z.re ≠ 0 → ∀ᶠ y in 𝓝 z, C y = C z)
    (ht' : ∀ z ∈ tsupport w, z.re = 0 → ∀ᶠ y in 𝓝 z, C y = if 0 < y.re then B else A)
    (he : ∀ g z, z ∈ tsupport w → z.re ≠ 0 → δ g z ∈ tsupport w → C (δ g z) = g • C z)
    (Z : Set ℍ → Word → ℝ)
    (hZA : ∀ d : Word, Regional (pullCup) (d • A) Z)
    (hZB : ∀ d : Word, Regional (pullCup) (d • B) Z)
    (hZ : ∀ z ∈ tsupport w, z.re ≠ 0 → ∀ d : Word, Regional (pullCup) (d • C z) Z) :
    (∫ z, w z * traceWedge (fderiv ℝ F z) (fderiv ℝ H z)) = -(Z B a - Z A a) := by
  obtain ⟨φ,hφ,hg⟩ := chamber_scalar ρ U V m h hw H hH hV hu hv Z
  let b := fun z => traceForm F H (φ (C z)) z
  have hb (Q) (z) (hz : z ∈ tsupport w) :
      ContDiffAt ℝ ∞ (traceForm F H (φ Q)) z :=
    traceForm_smooth (hF _ (hw.inside hz)) (hH _ (hw.inside hz)) (hφ _ _ (hw.inside hz))
  have hl (z) (hz : z ∈ tsupport w) (hz' : z.re ≠ 0) :
      b =ᶠ[𝓝 z] traceForm F H (φ (C z)) := by
    filter_upwards [hs z hz hz'] with y hy
    simp only [b,hy]
  have hc : (fun z => w z * curl b z) =ᵐ[volume] fun z =>
      w z * traceWedge (fderiv ℝ F z) (fderiv ℝ H z) := by
    filter_upwards [Half.off_line] with z hz'
    by_cases hz : z ∈ tsupport w
    · rw [trace_curl_of_local (hF _ (hw.inside hz)) (hH _ (hw.inside hz))
        (hφ _ _ (hw.inside hz)) (hl z hz hz')]
    simp [(notMem_tsupport_iff_eventuallyEq.mp hz).self_of_nhds]
  have hInt : Integrable (fun z => w z * curl b z) :=
    (weighted_integrable hw (fun z hz => trace_continuous (hF z hz) (hH z hz))).congr hc.symm
  have hwall (z) (hz : z ∈ tsupport w) (hz' : z.re = 0) :
      ∀ᶠ y in 𝓝 z, b y = if 0 < y.re then traceForm F H (φ B) y else traceForm F H (φ A) y := by
    filter_upwards [ht' z hz hz'] with y hy
    by_cases hy' : 0 < y.re <;> simp [b,hy,hy']
  obtain ⟨hb',heq⟩ := Half.green ⟨hw.smooth,hw.compact⟩ (hb A) (hb B)
    (fun z hz hz' => (hb (C z) _ hz).congr_of_eventuallyEq (hl z hz hz')) hwall hInt
  have hm' (g : Word) : ∀ᵐ z : ℂ, z ∈ tsupport w → δ g z ∈ tsupport w →
      b z = (b (δ g z)).comp (fderiv ℝ (δ g) z) := by
    filter_upwards [Half.off_line] with z hz' hz hd
    have hz₀ := hw.inside hz
    obtain ⟨r,_,hr⟩ := hg (C z) (hZ z hz hz') g
    simp only [b,he g z hz hz' hd]
    exact pull_frame hH ρ U V h.openSet hz₀ (hw.inside hd)
      ((ha g z hz₀).restrictScalars ℝ) (hφ _ _ hz₀) (hφ _ _ (hw.inside hd))
      (m g) r (hU g z hz₀) (hV g) hr
  rw [← integral_congr_ae hc,heq,h.cancel hw ha hm' hb',neg_zero,zero_sub]
  congr 1
  apply line_period h hw ht a hτ hm hp hi (hφ A) (hφ B) F H
  intro t
  obtain ⟨r,hr,h₁⟩ := hg A hZA a
  obtain ⟨s,hs,h₂⟩ := hg B hZB a
  rw [hA] at h₁
  rw [hB] at h₂
  rw [h₁ _ (hm t),h₂ _ (hm t),hr hA,hs hB]
  ring

end Shore

end Physical.Holonomy.Goldman.Periods
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
