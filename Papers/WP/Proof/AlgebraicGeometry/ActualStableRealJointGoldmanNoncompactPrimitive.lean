import Papers.WP.Proof.Geometry.NativeCoherentLift.NativeTruncatedFibreGraph
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanFiniteEquations

/-! The genuine noncompact deck splits every real central extension on finite relations. -/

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

open WP.V5.Stage1.CoherentLift

theorem noncompact_primitive
    (hNC : ¬ CompactSpace (OrbitSurface (nativeSurfaceGroup (Deck G.val) G.val.property.2)))
    (f : Word → Word → ℝ) (hf : ∀ a b c, barBoundary f a b c = 0) :
    ∃ z : Word → ℝ, f = diff z := by
  classical
  apply extend_finite_primitive
  intro S
  let _ : Group (Central G) := centre f hf
  let p : Central G →* Word := ⟨⟨Prod.fst,rfl⟩,fun _ _ => rfl⟩
  have hp : Function.Surjective p := fun a => ⟨(a,0),rfl⟩
  obtain ⟨r,hr,hP,_,_,β,hProj,hMul⟩ :=
    exists_nativeRegularPatch_finite_mul_relations (Deck G.val) G.val.property.2 S hNC
  obtain ⟨α,⟨e⟩⟩ :=
    exists_nativeRadiusPatch_freeFundamentalGroup (Deck G.val) G.val.property.2 hr hP
  let q := nativeRadiusPatchDeckHom (Deck G.val) G.val.property.2 r hr.le
  obtain ⟨σ,hσ⟩ := exists_lift_of_free p hp q e
  have ht (a : nativeFiniteMulSymbols S) : (σ (β a)).1 = a.val :=
    (DFunLike.congr_fun hσ (β a)).trans (hProj a)
  let z (a : Word) := if h : a ∈ nativeFiniteMulSymbols S then (σ (β ⟨a,h⟩)).2 else 0
  have hz (a : nativeFiniteMulSymbols S) : z a.val = (σ (β a)).2 := by
    simp only [z,dite_eq_left a.property]
  refine ⟨z,fun a ha b hb => ?_⟩
  let A : S := ⟨a,ha⟩
  let B : S := ⟨b,hb⟩
  change f (nativeFiniteMulFactor A).val (nativeFiniteMulFactor B).val =
    z (nativeFiniteMulFactor B).val - z (nativeFiniteMulProduct A B).val +
      z (nativeFiniteMulFactor A).val
  rw [hz,hz,hz,hMul,map_mul]
  let X := σ (β (nativeFiniteMulFactor A))
  let Y := σ (β (nativeFiniteMulFactor B))
  change f a b = Y.2 - (X.2 + Y.2 - f X.1 Y.1) + X.2
  rw [show X.1 = a from ht _, show Y.1 = b from ht _]
  ring

end Physical.Holonomy.Goldman.Periods

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
