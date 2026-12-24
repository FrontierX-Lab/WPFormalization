import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutSheetTransverse
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutReflectedTracks
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutGaugeMixed
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutMixedSequence

/-! Identify the cusp curvature and primitive exactly on the smaller presentation. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open WP.Geometry.Cohomology
open scoped DirectSum

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale Forget Pieces Forget.Descent WP.External.TopPairing
open Collision (stable_succ)
variable {g n : ℕ} (hr : 2 < 2 * g + n)

namespace Drop

attribute [local instance] finiteType
local notation "T₀" => markedProjection hr
local notation "C₀" => sourceConnections hr
local notation "S₀" => arrows hr
local notation "E₀" => exceptionConnection (connections hr) C₀ T₀
local notation "Y₀" => realDiagram S₀
local notation "U₀" => baseCover hr
local notation "V₀" => cover hr

attribute [local instance] OpenSmoothChartArrows.evenCohomologyCommRing
  OpenSmoothChartArrows.evenCohomologyAlgebra

local notation "IC" => OpenSmoothChartArrows.integrateEven Y₀ (WP.dimension g (n + 1))
  (FiniteCover.pair S₀ V₀)

open Physical OpenSmoothChartArrows MeasureTheory WP.External

local notation "d₀" => WP.dimension g (n + 1)
local notation "W₀" => exceptionWeight U₀ V₀ T₀

local notation "hr₁" => stable_succ hr

local notation "J₀" => Index (families hr₁)
local notation "R₁" => comparisons hr₁
local notation "Z₁" => realDiagram R₁
local notation "B₁" => Cutoffs.detConnection (FiniteCover.cutoffs (fullCover hr)) (R₁) (frames hr₁)
local notation "V" => RealModel d₀

open Filter
open scoped _root_.Topology ContDiff
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Statements WP.V5.Local.Representation
open WP.V5.Local.Joint WPSource WP.V5.GenuineChildCut
open WP.V5.Local.BorderedSource WP.V5.BoundaryRelabelProposal
open Physical.Holonomy.Goldman.Periods Physical.SmoothCurves
open BorderedWP Origin Physical.Surgery Filter
open scoped _root_.Topology

local notation "P₁" => actualWPPeripheral g (n + 1) (stable_succ hr)
local notation "M₁" => actualGeometricMarkingGroup (P₁)
local notation "C₁" => actualBorderedInversePrecompositionAction (P₁) 0 (M₁)
local notation "D₁" => actualWPPants g (n + 1) (stable_succ hr)
local notation "F₁" => actualWPStableFN g (n + 1) (stable_succ hr) 0 (fun _ => le_rfl)
local notation "ν₁" => actualWPStableMeasure g (n + 1) (stable_succ hr) 0 (fun _ => le_rfl)

open Physical.Boundary

set_option maxHeartbeats 2000000 in
-- The normalized circle action is evaluated on the same finite cover as the cap integrals.
theorem transverse_threshold :
    ∃ (σ : PositiveInternalCuffLengths g (n + 1) → MarkedClass (P₁) 0)
      (hσ : WaistSection (D₁) σ) (J : Identification g (C₁)) (N : Scalar hr₁ 0)
      (O : OrbifoldMeasureCharts (P₁) (sectionFN (F₁) hσ) (M₁) (C₁) (ν₁)),
      CuffSites (hr := hr₁) (sectionFN (F₁) hσ) (C₁) J (N.metrics.curvature 0) ∧
      Recharts (hr := hr₁) (C₁) J (N.metrics.curvature 0) ∧
      ActualReflection hr₁ J ∧ PairReads hr₁ J ∧
      (∀ i, Measurable (J.point hr₁ (sectionFN (F₁) hσ) O i)) ∧
      (∃ H, BoundedChart hr N H) ∧
      (2 < 2 * g + (n - 1) → ∀ (p q : Fin (n + 1)), p ≠ q →
      ∀ a : ℝ, 0 < a → a ≤ (turnRadius / 2) ^ 2 / 2 →
      ∃ A : TurnAtlas hr₁ p q, A.Transverse hr₁ ∧
      let θ := fun i x => (A.forms (J.point hr₁ (sectionFN (F₁) hσ) O i) x).1
      let T := fun i x => (A.forms (J.point hr₁ (sectionFN (F₁) hσ) O i) x).2
      ∃ δ, Shrinks (hr := hr₁) a δ ∧
      (∀ j b, Integrable (fun x => ((V₀).normalized S₀ b).realWeight x *
        liouville (N.metrics.curvature 0 ((V₀).piece b).target x +
          turn a (pairMoment p q ∘ J.point hr₁ (sectionFN (F₁) hσ) O ((V₀).piece b).target)
            (δ ((V₀).piece b).target j) (θ ((V₀).piece b).target) (T ((V₀).piece b).target) x))) ∧
      Tendsto (fun j => ∑ b, ∫ x, ((V₀).normalized S₀ b).realWeight x *
        liouville (N.metrics.curvature 0 ((V₀).piece b).target x +
          turn a (pairMoment p q ∘ J.point hr₁ (sectionFN (F₁) hσ) O ((V₀).piece b).target)
            (δ ((V₀).piece b).target j) (θ ((V₀).piece b).target) (T ((V₀).piece b).target) x))
        atTop (𝓝 ((ν₁) {x | a ≤ pairMoment p q x}).toReal)) := by
  have hd : 0 < d₀ := by rw [Collision.dimension_succ hr]; omega
  obtain ⟨σ,hσ,J,N,O,hj,hb,he₀,hrd,hm,hw⟩ := reflected_tracks hr₁ hd
  obtain ⟨⟨H,hH⟩,ht⟩ := hw _ (fullCover hr)
  refine ⟨σ,hσ,J,N,O,hj,hb,he₀,hrd,hm,⟨H,hH⟩,fun hs p q hp a ha hu => ?_⟩
  have hl : 2 < 2 * g + (n + 1 - 2) := hs
  obtain ⟨A,hA⟩ := transverse_atlas hr₁ hl hp
  let F := sectionFN (F₁) hσ
  let θ := fun i x => (A.forms (J.point hr₁ F O i) x).1
  let B := fun i x => (A.forms (J.point hr₁ F O i) x).2
  refine ⟨A,hA,?_⟩
  suffices h : ∃ δ, Shrinks (hr := hr₁) a δ ∧
      (∀ j b, Integrable (fun x => ((fullCover hr).normalized R₁ b).realWeight x *
        liouville (N.metrics.curvature 0 ((V₀).piece b).target x +
          turn a (pairMoment p q ∘ J.point hr₁ F O ((V₀).piece b).target)
            (δ ((V₀).piece b).target j) (θ ((V₀).piece b).target) (B ((V₀).piece b).target) x))) ∧
      Tendsto (fun j => ∑ b, ∫ x, ((fullCover hr).normalized R₁ b).realWeight x *
        liouville (N.metrics.curvature 0 ((V₀).piece b).target x +
          turn a (pairMoment p q ∘ J.point hr₁ F O ((V₀).piece b).target)
            (δ ((V₀).piece b).target j) (θ ((V₀).piece b).target) (B ((V₀).piece b).target) x))
        atTop (𝓝 ((ν₁) {x | a ≤ pairMoment p q x}).toReal) by
    simp_rw [full_weight] at h
    exact h
  refine ht (pairMoment p q) (measurable_pairMoment _ _) a ha θ B ?_ ?_
  · intro b x hx
    obtain ⟨m,hm,he⟩ := chart_lift hr hσ J O hb _ _ hx.2
    exact active_band hr₁ hl hp hu hm (he.mono fun _ hz => congrArg (pairMoment p q) hz)
      (fun hy => ⟨(A.forms_turn hl hp hm he hy).1,(A.forms_turn hl hp hm he hy).2.1⟩)
  intro b x hx hn
  obtain ⟨m,hm,he⟩ := (hb _ _ hx).1
  have hv : ∀ᶠ z in 𝓝 x, J.point hr₁ F O ((V₀).piece b).target z =
      forgetMarking (P₁) 0 (m z) := by
    filter_upwards [(smooth_open hr₁ _).eventually_mem hx,he] with z hz h
    obtain ⟨_,h⟩ := h
    exact (J.point_eq hr₁ F O hz).trans h
  refine active_turns hr₁ hl hp hu (m := m)
    (hv.mono fun _ hz => congrArg (pairMoment p q) hz)
    ((hb _ _ hx).2 m hm he (Nat.zero_lt_of_lt p.isLt)) hn ?_
  exact fun hy => (A.forms_turn hl hp hm hv hy).2.2

end Drop

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
