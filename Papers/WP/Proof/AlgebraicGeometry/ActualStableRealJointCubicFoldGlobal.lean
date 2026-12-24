import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicFoldLocal
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutPairScale

/-! Uniform estimates on the full support at each fixed background. -/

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



local notation "H" l:max y:max => spinEnergy K.N (i₀ l) (K.coreRadius (i₀ l)) y
local notation "J" v:max => SmoothCurves.rotation d₀ v

set_option maxHeartbeats 1100000 in
-- Use the finite subcover inside the core and the scale of the marked pair outside it.
theorem fold_majorant (P : J₀ → V → Alt d₀ 2)
    (hc : ∀ i, ContinuousOn (P i) ((Y₀).chart i))
    (hK : ActualReflection hr₁ K.J) (hN : GoodPotential hr₁ K.N)
    (ε : ℝ) (l : b₀) (j : ℕ) (hj : j < d₀) (N : ℕ) :
    ∃ (δ : ℝ) (b : V → ℝ), 0 < δ ∧ Integrable b ∧ (∀ y, 0 ≤ b y) ∧
      ∀ y ∈ interior hr (i₀ l), 0 < K.moment (i₀ l) y → K.moment (i₀ l) y < δ →
        ‖K.foldGapAt P ε l j y‖ ≤ K.moment (i₀ l) y ^ (N + 2) * b y := by
  classical
  let i := i₀ l
  have h (p : K.compactCore l) :
      ∃ (δ : ℝ) (b : V → ℝ), 0 < δ ∧ Integrable b ∧ (∀ y, 0 ≤ b y) ∧
        ∀ᶠ y in 𝓝 p.val, y ∈ K.compactCore l → y ∈ interior hr i →
          0 < K.moment i y → K.moment i y < δ →
            ‖K.foldGapAt P ε l j y‖ ≤ K.moment i y ^ (N + 2) * b y := by
    have hx := ((V₀).piece l).inside p.property.1
    by_cases hz : (sectionAt hr t).coord i p.val = 0
    · exact K.fold_gap_local P hc hK hN ε l j hj N hx hz
    obtain ⟨r,hp,hh⟩ := away_pair hr (sectionFN (F₁) K.waist) K.O K.J K.reads i
      (x := p.val) hx t hz
    refine ⟨r,fun _ => 0,hp,by simp,fun _ => le_rfl,?_⟩
    filter_upwards [eventually_nhdsWithin_iff.mp hh] with y hy _ hi _ hs
    exact (hs.not_ge (hy hi.2)).elim
  choose δ b hd hi hn hh using h
  obtain ⟨T,hT⟩ := (K.core_compact l).elim_nhds_subcover' _ fun y hy => hh ⟨y,hy⟩
  obtain ⟨r,hρ,hp⟩ := ((pair_scale hr (sectionFN (F₁) K.waist) K.O K.J K.reads
    (by norm_num : (0 : ℝ) < 1 / 2)).and self_mem_nhdsWithin).exists
  change 0 < r at hp
  have hδ : ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ p ∈ T, s < δ p :=
    (eventually_all_finset T).mpr fun p _ =>
      eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds (hd p))
  obtain ⟨a₀,ha,hsmall⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hδ
  have hnn (y : V) := Finset.sum_nonneg (s := T) fun p _ => hn p y
  refine ⟨min r a₀,fun y => ∑ p ∈ T, b p y,lt_min hp ha,
    integrable_finsetSum _ fun p _ => hi p,hnn,?_⟩
  intro y hy hm hs
  by_cases hw : ((V₀).normalized S₀ l).realWeight y = 0
  · rw [foldGapAt,hw,zero_mul,norm_zero]
    exact mul_nonneg (pow_nonneg hm.le _) (hnn y)
  have hsup := ((V₀).normalized S₀ l).supportReal hw
  have hcore : y ∈ K.compactCore l :=
    ⟨hsup,((hρ l t y hsup hy.2).2 (lt_min_iff.mp hs).1).le⟩
  obtain ⟨p,hp⟩ := Set.mem_iUnion.mp (hT hcore)
  obtain ⟨hp,hpy⟩ := Set.mem_iUnion.mp hp
  exact (hpy hcore hy hm (hsmall ⟨hm,(lt_min_iff.mp hs).2⟩ p hp)).trans
    (mul_le_mul_of_nonneg_left
      (Finset.single_le_sum (f := fun p => b p y) (fun p _ => hn p y) hp)
      (pow_nonneg hm.le _))

end MeasuredCut
end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
