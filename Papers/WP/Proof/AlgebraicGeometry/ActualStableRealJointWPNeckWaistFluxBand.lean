import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckWaistFluxTest

/-! Invariant tests on an annulus bounded by two positive moment levels. -/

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


open RingFlux
local notation "W₁" => FiniteCover.tracePartition S₀ V₀
local notation "Cₛ" => TestField (Y₀) K.strip
local notation "Pₛ" => AngleField (Y₀) K.strip

structure BandTest (a : ℝ) where
  k : ℕ
  f : ℝ → ℝ
  lo : ℝ
  positive : 0 < lo
  smooth : ContDiff ℝ 1 f
  left : ∀ z, z ≤ lo → f z = 0
  right : ∀ z, a / 4 ≤ z → f z = 0

variable (R : BandTest a)

def annularTest (R : BandTest a) (hK : ActualReflection hr₁ K.J) (hT : K.atlas.Transverse hr₁) :
    TestData (Y₀) K.strip (W₁) where
  exchange := FiniteCover.exchange S₀ V₀ V₀
  transport := K.strip_change
  open_set := K.strip_open
  test :=
    { val := K.ringTest R.k R.f
      regular := fun _ _ => K.ring_regular R.k R.smooth
      change := by
        intro e y hy hm
        rw [ringTest, ringTest, Set.indicator_of_mem hm,
          Set.indicator_of_mem ((K.strip_change e y hy).mp hm),
          K.moment_change e y hy hm.1, (K.dense_barrier hK hT 0).invariant R.k e y hy hm.1] }
  off := fun _ _ => K.ring_off hK hT R.k R.positive R.left R.right

def LocalChange (q : Pₛ) : Prop :=
  ∀ (i : J₀) (y : V), y ∈ K.strip i → liouville (Ω₁ i y) ≠ 0 →
    q.angle i y = 0 ∨
    ∀ u, (∀ v, (Ω₁ i y) ![u, v] = -fderiv ℝ (K.moment i) y v) →
      q.angle i y ![u] = 0 ∧ ∃ r : ℝ, ∀ v, q.bend i y ![u, v] = r * q.angle i y ![v]

def angularMass (p : Pₛ) (l : b₀) (x : V) :=
  (W₁).weight l x * flux ((Ω₁ (i₀ l) x) - K.momentAt l x • p.bend (i₀ l) x)
    (a • p.bend (i₀ l) x) (a • p.angle (i₀ l) x) (fderiv ℝ (K.ringTest R.k R.f (i₀ l)) x)

theorem angular_change (hK : ActualReflection hr₁ K.J) (hT : K.atlas.Transverse hr₁)
    (q : Pₛ) (hq : K.LocalChange q) :
    Vanishing (fun l x => K.angularMass R (K.physicalPhase.add q) l x -
      K.angularMass R K.physicalPhase l x) := by
  let D := K.annularTest R hK hT
  refine rank_shell D K.physicalClosed K.physicalPhase q K.physicalMoment a ?_
  intro i y hy
  have hn := dense_rank (sectionFN (F₁) K.waist) (C₁) K.J _ K.cuffs i y hy.1.2
  refine (hn.and_eventually ((K.strip_open i).eventually_mem hy)).mono ?_
  rintro z ⟨hrank, hz⟩
  rcases hq i z hz hrank with he | hu
  · exact .inl he
  obtain ⟨τ, ht, hT', hQ⟩ := K.regular_turn i hz.1.2 hrank
    (hz.2.trans (half_lt_self K.positive))
  have hτ : τ ≠ 0 := fun ht' =>
    zero_ne_one (((K.connection i z).toAlternatingMap.map_coord_zero 0 ht').symm.trans ht)
  exact .inr ⟨τ, hτ, K.ring_speed R.k R.smooth hz hrank hQ, ht, hT', hQ, hu τ hQ⟩

end MeasuredCut
end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
