import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutAngleAnnularMass

/-! Compare the angular term of the level integral on the whole physical annulus. -/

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


def radialIntegral (ε δ : ℝ) := ∑ l, ∫ y, K.capRing ε δ l y

theorem radial_limit (ε : ℝ) :
    Tendsto (K.radialIntegral ε) (𝓝[>] (0 : ℝ))
      (𝓝 (capVolume hr t 0 0 - capVolume hr t 0 a)) := by
  have ht := tendsto_finsetSum Finset.univ fun l _ => K.core_limit ε l
  have he (δ : ℝ) : K.radialIntegral ε δ =
      (∑ l, ∫ y, K.coreMass ε δ l y) - (capVolume hr t 0 a - capVolume hr t 0 0) := by
    rw [← K.one_factor_mass ε δ,← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun l _ =>
      integral_sub (K.core_integrable ε δ l) ((K.one_factor_sum ε δ).1 l)
  rw [funext he]
  simpa only [Finset.sum_const_zero,zero_sub,neg_sub] using
    ht.sub_const (capVolume hr t 0 a - capVolume hr t 0 0)

def ringGap (S : K.PatchList) (k : ℝ → ℕ) (ε : ℝ) (s : ℝ) :=
  limUnder atTop (K.innerIntegral S (k s) s) - K.radialIntegral ε s

theorem ring_gap_limit (hK : ActualReflection hr₁ K.J) (hT : K.atlas.Transverse hr₁)
    {S : K.PatchList} (hS : K.FullBand S) (k : ℝ → ℕ) (ε : ℝ) :
    Tendsto (K.ringGap S k ε) (𝓝[>] (0 : ℝ))
      (𝓝 (capVolume hr t 0 a - ((ν₁) {z | a ≤ pairMoment 0 t.succ z}).toReal)) := by
  have ht : Tendsto (fun s => limUnder atTop (K.innerIntegral S (k s) s)) (𝓝[>] (0 : ℝ))
      (𝓝 (capVolume hr t 0 0 - ((ν₁) {z | a ≤ pairMoment 0 t.succ z}).toReal)) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [K.inner_limit S hK hT hS] with s hs using (hs (k s)).limUnder_eq.symm
  have hh := ht.sub (K.radial_limit ε)
  rw [sub_sub_sub_cancel_left] at hh
  exact hh

theorem ring_gap_iff (hK : ActualReflection hr₁ K.J) (hT : K.atlas.Transverse hr₁)
    {S : K.PatchList} (hS : K.FullBand S) (k : ℝ → ℕ) (ε : ℝ) :
    ((ν₁) {z | a ≤ pairMoment 0 t.succ z}).toReal = capVolume hr t 0 a ↔
      Tendsto (K.ringGap S k ε) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have h := K.ring_gap_limit hK hT hS k ε
  constructor
  · intro he
    rwa [he,sub_self] at h
  intro ht
  exact (sub_eq_zero.mp (tendsto_nhds_unique h ht)).symm

end MeasuredCut
end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
