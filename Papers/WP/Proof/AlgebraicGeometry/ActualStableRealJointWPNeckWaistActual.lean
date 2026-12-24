import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckWaistTransverse
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckWaistBased
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPShortProjection

/-! Local tests for logarithms along a transverse waist orbit. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function Filter Metric
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Drop.Cycles

open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits WP.Geometry.Cohomology
open WP.Geometry.Prestable ComplexEtale Forget Pieces Forget.Descent
open Collision (stable_succ)
variable {g n : ℕ} (hr : 2 < 2 * g + n)
attribute [local instance] finiteType
local notation "S₀" => arrows hr
local notation "Y₀" => realDiagram S₀
local notation "d₀" => WP.dimension g (n + 1)
local notation "J₀" => Index (families (stable_succ hr))
local notation "V" => Model d₀
local notation "c₁" => complexify d₀
local notation "c₂" => ContinuousLinearEquiv.symm c₁
local notation "Q" => source hr
local notation "D₀" i:max => LocalChart.domain (FramedChart.coordinates (Q i))
local notation "H₀" => cover hr
variable (t : Fin n)

open WP.External.TopPairing WP.External OpenSmoothChartArrows WP.V5.GenuineChildCut
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Statements WP.V5.Local.Representation
open WP.V5.Local.Joint WPSource
open WP.V5.Local.BorderedWP
open WP.V5.Local.BorderedSource WP.V5.BoundaryRelabelProposal
open Physical.Holonomy.Goldman.Periods Physical.Holonomy.Goldman.Periods.Filling
open Surface Surface.Realizable Physical Physical.Surgery ShortExit
open Reflection Developing.Mirror Origin Origin.Observation
open scoped UpperHalfPlane MatrixGroups
local notation "h₁" => stable_succ hr
local notation "P₁" => actualWPPeripheral g (n + 1) h₁
local notation "R₁" => actualWPReference g (n + 1) h₁
local notation "Raw" => BorderedWP.MarkedRepresentation P₁ 0
local notation "X₁" => BorderedWP.MarkedClass P₁ 0
local notation "I₁" => Fin d₀
local notation "β" => Deck (Subtype.val (R₁))
local notation "PM" y:max => pairMoment 0 (Fin.succ t) (forgetMarking (P₁) 0 y)

open WP.V5.Local.ConformalWitness.ScreenedFiniteCap WP.Geometry.HyperbolicModel

open Physical.Boundary Physical.SmoothCurves

variable {hr} {t} {a : ℝ} (K : MeasuredCut hr t a)

local notation "V₁" => Model (WP.dimension g (n + 1))
local notation "J₁" => Index (families (stable_succ hr))
local notation "C₁" => actualBorderedInversePrecompositionAction (P₁) 0
  (actualGeometricMarkingGroup (P₁))

def readsPoint (i : J₁) (x : V₁) (m : X₁) : Prop :=
  x ∈ D₀ i ∧ ∃ hs : Smooth ((Q).curve i x).prestable.projection,
    K.J.proj ((Q).curve i x) hs = forgetMarking (P₁) 0 m

theorem read_reflected (τ : Raw → Raw) (k : X₁ → (Q).Orbits) (hk : Reflected hr τ k)
    (h : ∀ (Y : Physical.Object g (n + 1)) (hs : Smooth Y.prestable.projection) (u : Raw),
       UniformizedBy h₁ Y u → K.J.proj Y hs = toModuli (τ u))
    (i : J₁) (x : V₁) (m : X₁) :
    readsPoint K i x m ↔ ∃ hx : x ∈ D₀ i, (Q).orbit ⟨i, x, hx⟩ = k m := by
  constructor
  · rintro ⟨hx, hs, he⟩
    obtain ⟨u, hu⟩ := uniformizes h₁ ((Q).curve i x)
    have he' := (h _ hs u hu).symm.trans he
    exact ⟨hx, (rawPoint_eq hr i hx hu (rfl : toModuli u = toModuli u)).symm.trans
      (hk.2.2 m u he').symm⟩
  rintro ⟨hx, he⟩
  obtain ⟨u, hu, hu'⟩ := hk.2.1 m
  obtain ⟨hs, hs'⟩ := rawPoint_lift hr i hx (he.trans hu').symm
  exact ⟨hx, hs, (h _ hs u hs').trans (congrArg (forgetMarking (P₁) 0) hu)⟩

theorem second_winding (hK : ActualReflection h₁ K.J) :
    ∃ δ : ℝ, 0 < δ ∧
    ∀ (D : ReferencePants (R₁) (P₁) g) (F : ClassicalFNCoordinates D 0)
      (i j : I₁), BasedWaist D i 0 t.succ → i ≠ j → ∀ m, cuff D j m < δ →
      ∀ (l : Fin (Drop.finite hr).choose) (b : ℝ → V₁), b 0 ∈ ((H₀).piece l).support →
        Continuous b → (∃ d : ℕ, 0 < d ∧ Periodic b (d : ℝ)) →
        (∀ r, readsPoint K ((H₀).piece l).target (b r) (waistTurn F j r m)) →
        ZeroWinding (fun r => transverseCoord hr t ((H₀).piece l).target (b r)) := by
  obtain ⟨s, T, hT, ht, he, τ, hτ, h⟩ := reflected_projection hr K.J hK
  obtain ⟨k, hk⟩ := reflected_orbit hr s he τ hτ T ht hT
  obtain ⟨δ, hδ, hd⟩ := waist_transverse hr t s he τ hτ T hT ht K.stable k hk
  refine ⟨δ, hδ, ?_⟩
  intro D F i j hi hij m hm l b hb hc hp hr'
  apply hd D F i j hi hij m hm l b hb
  exact ⟨hc, hp, fun r => (read_reflected K τ k hk h _ _ _).mp (hr' r)⟩

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Drop.Cycles
