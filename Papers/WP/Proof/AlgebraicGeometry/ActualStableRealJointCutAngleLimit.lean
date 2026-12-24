import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutAngleInner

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


variable (S : K.PatchList)

theorem inner_exact (hK : ActualReflection hr₁ K.J) (hT : K.atlas.Transverse hr₁)
    (hS : K.FullBand S) :
    ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ (k j : ℕ), 2 * shieldSize j ≤ shieldSize k →
      (∀ l, Integrable (K.innerRing S k j s l)) ∧
        a * (∑ l, ∫ y, K.innerRing S k j s l y) = K.sectionIntegral j := by
  obtain ⟨r,hp,hc⟩ := hS.2
  have ha := K.positive
  have hr' : 0 < min r (a / 4) / 8 := by positivity
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hr')] with s hs hu
  change 0 < s at hs
  change s < min r (a / 4) / 8 at hu
  intro k j hj
  rw [K.inner_ring_eq S k j hs le_rfl]
  exact K.joined_ring_exact S k _ hK hT hj (min_le_right r (a / 4))
    (fun i x hx hm => (hc i x hx.1 (lt_min_iff.mp hm).1).1) (by positivity)
    (by linarith) hs (by linarith)

def innerIntegral (k : ℕ) (s : ℝ) (j : ℕ) :=
  a * (∑ l, ∫ y, K.innerRing S k j s l y)

theorem inner_limit (hK : ActualReflection hr₁ K.J) (hT : K.atlas.Transverse hr₁)
    (hS : K.FullBand S) :
    ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ k, Tendsto (K.innerIntegral S k s) atTop
      (𝓝 (capVolume hr t 0 0 - ((ν₁) {z | a ≤ pairMoment 0 t.succ z}).toReal)) := by
  filter_upwards [K.inner_exact S hK hT hS] with s hs k
  apply (K.section_volume hK hT).congr'
  have ht : Tendsto (fun j => 2 * shieldSize j) atTop (𝓝 0) := by
    simpa using shieldSize_limit.const_mul 2
  filter_upwards [ht.eventually (gt_mem_nhds (shieldSize_bounds k).1)]
    with j hj using (hs k j hj.le).2.symm

end MeasuredCut
end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
