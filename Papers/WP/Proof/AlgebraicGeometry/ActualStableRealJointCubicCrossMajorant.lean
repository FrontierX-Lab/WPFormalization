import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicCrossLocal

/-! A single integrable envelope for all transverse axes and annular widths. -/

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

namespace MeasuredCut

variable {hr} {t : Fin n} {a : ℝ} (K : MeasuredCut hr t a)

local notation "X₁" => BorderedWP.MarkedClass (P₁) 0
local notation "G₁" => actualWPReference g (n + 1) (stable_succ hr)
local notation "mv" => BorderedWP.move (P₁) 0 (C₁)
local notation "π₁" => forgetMarking (P₁) 0
open Physical.Holonomy Weak


open Surface.Realizable WP.V5.Local.WeilPetersson
local notation "Lw" m:max w:max => (fun y => Outside.distance (m y) (Subtype.val w))

local notation "Ω₁" i:max x:max => K.N.metrics.curvature 0 i x
local notation "B₂" j:max i:max x:max => (K.N.metrics.curvature 0 + K.correctionForm j) i x


open _root_.AlgebraicGeometry
local notation "A₀" => domains hr₁
local notation "c₁" => complexify d₀
local notation "F₀" => forget hr

local notation "b₀" => Fin (Exists.choose (finite hr))
local notation "i₀" b:max => Cutoff.target (FiniteCover.piece V₀ b)
local notation "Y₁" i:max x:max =>
  Pieces.curve (domains hr) (Projection.onIndex F₀ i) (Projection.onChart F₀ i (c₁ x))

local notation "Vd" => Model d₀
local notation "N₁" => BorderedWP.Moduli (P₁) 0
local notation "Raw" => BorderedWP.MarkedRepresentation (P₁) 0
local notation "Y₂" i:max y:max => Pieces.curve (domains hr₁) i y
local notation "T₁" t:max => pairTurn hr₁ 0 (Fin.succ t)
open Cycles Function

local notation "Dom" i:max => LocalChart.domain (FramedChart.coordinates (source hr i))
local notation "c₂" => ContinuousLinearEquiv.symm c₁

open _root_.CategoryTheory
local notation "Qd" => source hr

variable {i j : Index (families (stable_succ hr))} {x : RealModel (WP.dimension g (n + 1))}


open Physical.Weak.Annuli
local notation "ρ₀" => Collision.Weight.squared (W₀ t) (sectionAt hr t)




local notation "J" v:max => SmoothCurves.rotation d₀ v

set_option maxHeartbeats 1250000 in
-- Use a finite subcover of the outer chart support while keeping the inner data arbitrary.
theorem cross_bend_majorant (hN : GoodPotential hr₁ K.N) (ε : ℝ) (l : b₀) (j : ℕ)
    (hj : j < d₀) (N : ℕ) (D : ℝ) {C F : ℝ} (hC : 0 ≤ C) (hF : 0 ≤ F) :
    let i := i₀ l
    let w := ((V₀).normalized S₀ l).realWeight
    let T := fun y => -(localized hr t ε).curvature.val i y
    let β := collisionAngular hr t ε i
    ∃ b : V → ℝ, Integrable b ∧ (∀ y, 0 ≤ b y) ∧
      ∀ y ∈ interior hr i,
        let Q := Ω₁ i y
        ∀ (m : ℝ) (Y : V) (ξ : V →L[ℝ] ℝ),
          0 < m → m ≤ K.moment i y →
          ‖β y ![Y]‖ ≤ C * m ^ (N + 2) → ‖Y‖ ≤ D * m ^ (N + 3) →
          (∀ u, ((ξ + capSlot Q Y) u) ^ 2 ≤ F * m ^ (2 * N + 6) * Q ![u,J u]) →
          ‖w y * bendCoeff Q (T y) (β y) ξ j‖ ≤ m ^ (N + 2) * b y := by
  intro i w T β
  let S := ((V₀).piece l).realSupport
  have h (p : S) : ∃ b : V → ℝ, Integrable b ∧ (∀ y, 0 ≤ b y) ∧
      ∀ᶠ y in 𝓝 p.val, y ∈ interior hr i →
        let Q := Ω₁ i y
        ∀ (m : ℝ) (Y : V) (ξ : V →L[ℝ] ℝ),
          0 < m → m ≤ K.moment i y →
          ‖β y ![Y]‖ ≤ C * m ^ (N + 2) → ‖Y‖ ≤ D * m ^ (N + 3) →
          (∀ u, ((ξ + capSlot Q Y) u) ^ 2 ≤ F * m ^ (2 * N + 6) * Q ![u,J u]) →
          ‖w y * bendCoeff Q (T y) (β y) ξ j‖ ≤ m ^ (N + 2) * b y :=
    K.cross_bend_local hN ε l j hj N D hC hF (((V₀).piece l).inside p.property)
  choose b hi hn hh using h
  obtain ⟨A,hA⟩ := ((V₀).piece l).compactReal.elim_nhds_subcover' _ fun y hy => hh ⟨y,hy⟩
  have hnn (y : V) := Finset.sum_nonneg (s := A) fun p _ => hn p y
  refine ⟨fun y => ∑ p ∈ A, b p y,integrable_finsetSum _ fun p _ => hi p,hnn,?_⟩
  intro y hy Q m Y ξ hm hm' he hY hz
  by_cases hw : w y = 0
  · rw [hw,zero_mul,norm_zero]
    exact mul_nonneg (pow_nonneg hm.le _) (hnn y)
  obtain ⟨p,hp⟩ := Set.mem_iUnion.mp (hA (((V₀).normalized S₀ l).supportReal hw))
  obtain ⟨hp,hpy⟩ := Set.mem_iUnion.mp hp
  exact (hpy hy m Y ξ hm hm' he hY hz).trans (mul_le_mul_of_nonneg_left
    (Finset.single_le_sum (f := fun p => b p y) (fun p _ => hn p y) hp)
    (pow_nonneg hm.le _))

end MeasuredCut
end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
