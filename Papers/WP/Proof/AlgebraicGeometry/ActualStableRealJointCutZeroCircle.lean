import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutActiveBand
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutZeroAngular

/-! Actual, unregularized curvature with variable-width corrections recovers the retained mass. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open scoped Topology
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter WP.Geometry.Cohomology

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale MeasureTheory WP.External.TopPairing WP.External
open OpenSmoothChartArrows WP.V5.GenuineChildCut Set
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Statements WP.V5.Local.Representation
open WP.V5.Local.Joint WPSource

open Physical Physical.SmoothCurves Physical.Holonomy Physical.Holonomy.Goldman
open Physical.Holonomy.Goldman.Periods
open Pieces Pieces.Moving.FibreIntegral Physical.Liouville BorderedWP Origin
open Drop Drop.Extension Drop.Genus Pieces.Moving
variable {g n : ℕ} (h : 2 < 2 * g + n)

open WP.V5.Local.BorderedSource WP.V5.BoundaryRelabelProposal Physical.Surgery

local notation "Pₙ" => actualWPPeripheral g n h
local notation "Mₙ" => actualGeometricMarkingGroup (Pₙ)
local notation "Cₙ" => actualBorderedInversePrecompositionAction (Pₙ) 0 (Mₙ)
local notation "Dₙ" => actualWPPants g n h
local notation "Fₙ" => actualWPStableFN g n h 0 (fun _ => le_rfl)
local notation "νₙ" => actualWPStableMeasure g n h 0 (fun _ => le_rfl)

local notation "d₀" => WP.dimension g n
local notation "V" => RealModel d₀

open Boundary

set_option maxHeartbeats 1700000 in
-- The two mass formulas share a dependent chart family and a regularization.
theorem zero_circle (hd : 0 < WP.dimension g n) :
    ∃ (σ : PositiveInternalCuffLengths g n → MarkedClass (Pₙ) 0)
      (hσ : WaistSection (Dₙ) σ) (J : Identification g (Cₙ)) (N : Scalar h 0)
      (O : OrbifoldMeasureCharts (Pₙ) (sectionFN (Fₙ) hσ) (Mₙ) (Cₙ) (νₙ)),
      CuffSites (hr := h) (sectionFN (Fₙ) hσ) (Cₙ) J (N.metrics.curvature 0) ∧
      Recharts (hr := h) (Cₙ) J (N.metrics.curvature 0) ∧
      PairReads h J ∧
      (∀ i, Measurable (J.point h (sectionFN (Fₙ) hσ) O i)) ∧
      ∀ (m : ℕ) (A : (domains h).FiniteCover m),
      2 < 2 * g + (n - 2) → ∀ (p q : Fin n), p ≠ q →
      ∀ a : ℝ, 0 < a → a ≤ (turnRadius / 2) ^ 2 / 2 →
      ∀ (θ : Index (families h) → V → Alt d₀ 1) (T : Index (families h) → V → Alt d₀ 2),
      (∀ i, ∀ x ∈ smoothOpen h i, ∀ m : V → MarkedClass (Pₙ) 0, Represented m x →
        (∀ᶠ z in 𝓝 x, J.point h (sectionFN (Fₙ) hσ) O i z = forgetMarking (Pₙ) 0 (m z)) →
        pairMoment p q (forgetMarking (Pₙ) 0 (m x)) < turnRadius ^ 2 / 2 →
        ContinuousAt (θ i) x ∧ ContinuousAt (T i) x ∧
        ∀ (τ : V) (c : ℝ → V), c 0 = x → HasDerivAt c τ 0 →
        (∀ᶠ t in 𝓝 0, m (c t) = pairTurn h p q t (m x)) →
          θ i x ![τ] = 1 ∧ ∀ v, T i x ![τ, v] = 0) →
      ∃ δ, Shrinks (hr := h) a δ ∧
      Tendsto (fun j => ∑ b, ∫ x, (A.normalized (comparisons h) b).realWeight x *
        liouville (N.metrics.curvature 0 (A.piece b).target x +
          Physical.Surgery.turn a (pairMoment p q ∘ J.points h (sectionFN (Fₙ) hσ) O A b)
            (δ (A.piece b).target j) (θ (A.piece b).target) (T (A.piece b).target) x))
        atTop (𝓝 ((νₙ) {x | a ≤ pairMoment p q x}).toReal) := by
  obtain ⟨σ, hσ, J, N, O, hJ, hB, hR, hm, hw⟩ := zero_tracks h hd
  refine ⟨σ, hσ, J, N, O, hJ, hB, hR, hm, fun l A hs p q hp a ha hr θ T ht => ?_⟩
  let F := sectionFN (Fₙ) hσ
  have hnear (i) (x) (hx : x ∈ smoothOpen h i) (m : V → MarkedClass (Pₙ) 0)
      (hu : ∀ᶠ z in 𝓝 x, ∃ r, J.proj ((domains h).curve i (complexify _ z)) r =
        forgetMarking (Pₙ) 0 (m z)) :
      ∀ᶠ z in 𝓝 x, J.point h F O i z = forgetMarking (Pₙ) 0 (m z) := by
    filter_upwards [(smooth_open h i).eventually_mem hx, hu] with z hz hb
    obtain ⟨_, hb⟩ := hb
    exact (J.point_eq h F O hz).trans hb
  refine hw l A (pairMoment p q) (measurable_pairMoment _ _) a ha θ T ?_ ?_
  · intro b x hx
    obtain ⟨m, hu, he⟩ := (hB (A.piece b).target x hx.2).1
    have hv := hnear _ _ hx.2 m he
    exact active_band h hs hp hr hu
      (hv.mono fun _ hz => congrArg (pairMoment p q) hz)
      (fun hy => ⟨(ht _ _ hx.2 m hu hv hy).1, (ht _ _ hx.2 m hu hv hy).2.1⟩)
  intro b x hx hn
  obtain ⟨m, hu, he⟩ := (hB (A.piece b).target x hx).1
  have hv := hnear _ _ hx m he
  refine active_turns h hs hp hr (m := m)
    (hv.mono fun _ hz => congrArg (pairMoment p q) hz)
    ((hB _ _ hx).2 m hu he (Nat.zero_lt_of_lt p.isLt)) hn ?_
  exact fun hy => (ht _ _ hx m hu hv hy).2.2

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
