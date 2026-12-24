import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPThinTorusSite

/-! Construct all regular marked lifts on one common site. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open WP.External.TopPairing (insertionCoeff)

namespace Sparse

open WP.Geometry.Cohomology Filter
open scoped _root_.Topology ContDiff

open ComplexEtale MeasureTheory WP.External.TopPairing WP.External
open OpenSmoothChartArrows WP.V5.GenuineChildCut Set
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Statements WP.V5.Local.Representation
open WP.V5.Local.Joint WPSource


open Physical Physical.Surgery
namespace Torus
open WP.V5.Local.BorderedWP
open WP.V5.Local.BorderedSource WP.V5.BoundaryRelabelProposal
open Holonomy.Goldman.Periods Origin Origin.Observation
open scoped UpperHalfPlane MatrixGroups
open ComplexEtale.Forget
open Collision
open Surface.Realizable ShortExit
open WP.Geometry.HyperbolicGaps.Normal.BasedPair WP.V5.Local.CoreMarking
variable {g n : ℕ} (h : 2 < 2 * g + n)
local notation "P₀" => actualWPPeripheral g n h
local notation "R₀" => actualWPReference g n h
local notation "X₀" => BorderedWP.MarkedClass (P₀) 0
local notation "I₀" => Fin (WP.dimension g n)
local notation "U₀" => BorderedWP.Moduli (P₀) 0
local notation "M₀" => actualGeometricMarkingGroup (P₀)
local notation "C₀" => actualBorderedInversePrecompositionAction (P₀) 0 M₀
local notation "B₀" => MappingClass (P₀) M₀
local notation "Raw" => BorderedWP.MarkedRepresentation (P₀) 0
local notation "V" => RealModel (WP.dimension g n)


open Holonomy

local notation "L₀" => I₀ → ℝ

local notation "d₀" => WP.dimension g n
open Boundary


open Physical.SmoothCurves Physical.Holonomy Physical.Holonomy.Goldman
open Physical.Holonomy.Goldman.Periods
open Pieces Pieces.Moving.FibreIntegral Physical.Liouville BorderedWP Origin
open Drop Drop.Extension Drop.Genus Pieces.Moving
local notation "D₀" => actualWPPants g n h
local notation "F₀" => actualWPStableFN g n h 0 (fun _ => le_rfl)
local notation "ν₀" => actualWPStableMeasure g n h 0 (fun _ => le_rfl)
local notation "J₀" => Index (families h)
variable {b : ℕ} (W : (domains h).FiniteCover b)

variable (X : Site h W)

def Site.view (i : J₀) := X.J.point h (sectionFN (F₀) X.waist) X.O i

set_option maxHeartbeats 800000 in
-- Use one marked lift for all the charts, including each change of marking.
theorem lift (hn : 0 < n) (i : J₀) {x : V} (hx : x ∈ smoothOpen h i) :
    ∃ m, Represented m x ∧ (∀ᶠ y in 𝓝 x, X.view h W i y = forgetMarking (P₀) 0 (m y)) ∧
      AllRecharts h m x (X.N.metrics.curvature 0 i x) := by
  obtain ⟨m,hm,he⟩ := (X.plots i x hx).1
  have hv : ∀ᶠ z in 𝓝 x, X.view h W i z = forgetMarking (P₀) 0 (m z) := by
    filter_upwards [(smooth_open h _).eventually_mem hx,he] with z hz hh
    obtain ⟨_,hh⟩ := hh
    exact (X.J.point_eq h (sectionFN (F₀) X.waist) X.O hz).trans hh
  refine ⟨m,hm,hv,?_⟩
  intro c D F
  refine (X.plots i x hx).2 _ (hm.move (C₀) c) ?_ hn D F
  filter_upwards [(smooth_open h i).eventually_mem hx,hv] with y hy hy'
  have h' : forgetMarking (P₀) 0 (m y) = forgetMarking (P₀) 0 ((move (P₀) 0 (C₀) c) (m y)) :=
    ((C₀).orbit_fibres _ _).mpr ⟨c,rfl⟩
  exact ⟨hy.2,(X.J.point_eq h (sectionFN (F₀) X.waist) X.O hy).symm.trans (hy'.trans h')⟩

theorem listens (hn : 0 < n) (i : J₀) {x : V} (hx : x ∈ smoothOpen h i) :
    ∃ᶠ y in 𝓝 x, Listens h (X.view h W i) (X.N.metrics.curvature 0 i) y :=
  ((frequent_regular _ _ _ _ X.cuffs X.positive i x hx).and_eventually
    ((smooth_open h i).eventually_mem hx)).mono fun _ hy => ⟨hy.1,lift h W X hn i hy.2⟩

variable {κ : Type} {p q : κ → Fin n} (A : ∀ i, TurnAtlas h (p i) (q i))

theorem bands (hn : 0 < n) (hs : 2 < 2 * g + (n - 2))
    (hp : ∀ i, p i ≠ q i) {a : κ → ℝ} (ha : Tiny a)
    (i : J₀) {x : V} (hx : x ∈ smoothOpen h i) :
    Bands h p q A a (X.view h W i) x := by
  obtain ⟨m,hm,hv,_⟩ := lift h W X hn i hx
  intro j
  exact active_band h hs (hp j) (ha j).1 hm
    (hv.mono fun _ hz => congrArg (pairMoment (p j) (q j)) hz)
    (fun hy => ⟨((A j).forms_turn hs (hp j) hm hv hy).1,
      ((A j).forms_turn hs (hp j) hm hv hy).2.1⟩)

end Torus

end Sparse

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
