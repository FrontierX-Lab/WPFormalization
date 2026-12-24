import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanMirrorLagrangian

/-! Transport of holonomy jets in a fixed frame on one side of a physical cut. -/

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

variable {g n : ℕ} {hr : 2 < 2 * g + n}
  {G : CofiniteSurfaceGroup} {P : PeripheralSystem G.val n}
  {D : ReferencePants G P g} {L : Fin n → ℝ} (F : ClassicalFNCoordinates D L)
  {M : WPSource.GeometricMarkingGroup P}
  (C : BorderedWP.InversePrecompositionAction P L M)

local notation "d₀" => WP.dimension g n
local notation "V" => RealModel (WP.dimension g n)
local notation "X₀" => BorderedWP.MarkedClass P L
local notation "Word" => Deck G.val
local notation "Raw" => BorderedWP.MarkedRepresentation P L
local notation "Idx" => Index (families hr)

variable {u : RealModel (WP.dimension g n) → BorderedWP.MarkedRepresentation P L}
  {x : RealModel (WP.dimension g n)} {j : Fin (WP.dimension g n)}
  {m : RealModel (WP.dimension g n) → BorderedWP.MarkedClass P L}

local notation "Z₀" => BorderedWP.toMarkedClass ∘ u

variable {u' : RealModel (WP.dimension g n) → BorderedWP.MarkedRepresentation P L}
local notation "Z₁" => BorderedWP.toMarkedClass ∘ u'

theorem frame_velocity (hu : Regular u x) (hu' : Regular u' x)
    {a : Word} {k l : PSL2}
    (h : ∀ᶠ z in 𝓝 x, (u' z).val.hom a = k * (u z).val.hom a * l) (v : V) :
    velocity hu' v a = act k (velocity hu v a) := by
  let γ := Liouville.ray x v
  have hγ : γ 0 = x := ray_zero _ _
  have hd : HasDerivAt γ v 0 := ray_derivative _ _ _
  have hg : Tendsto γ (𝓝 0) (𝓝 x) := hγ ▸ hd.continuousAt
  have hs := ((Jet.const k).mul (velocity_along hu γ hγ hd a)).mul (Jet.const l)
  simp only [map_zero, zero_add, add_zero] at hs
  exact (velocity_along hu' γ hγ hd a).unique
    (hs.congr ((hg.eventually h).mono fun _ hz => Eq.symm hz))

def OnShore (u u' : V → Raw) (x : V) (k : PSL2) (a : Word) : Prop :=
  ∀ᶠ z in 𝓝 x, (u' z).val.hom a = k * (u z).val.hom a * k⁻¹

theorem shore_action {a : Word} {k : PSL2} (h : OnShore u u' x k a) (X : Mat) :
    act ((u' x).val.hom a) (act k X) = act k (act ((u x).val.hom a) X) := by
  rw [Filter.Eventually.self_of_nhds h, ← act_mul, inv_mul_cancel_right, act_mul]

theorem shore_chain (hu : Regular u x) (hu' : Regular u' x)
    {K : Subgroup Word} {k : PSL2} {c : Chain G}
    (hc : Supported c K) (h : ∀ a ∈ K, OnShore u u' x k a) (v w : V) :
    evaluate c (cup (u' x) (velocity hu' v) (velocity hu' w)) =
      evaluate c (cup (u x) (velocity hu v) (velocity hu w)) := by
  apply congrArg List.sum
  apply List.map_congr_left
  intro p hp
  obtain ⟨ha,hb⟩ := hc p hp
  dsimp only [cup]
  rw [frame_velocity hu hu' (h _ ha), frame_velocity hu hu' (h _ hb),
    shore_action (h _ ha), trace_act]

end Physical.Holonomy.Goldman.Periods

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
