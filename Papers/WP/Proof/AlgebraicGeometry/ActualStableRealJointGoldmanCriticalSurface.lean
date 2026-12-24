import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanInverseObservation
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanPointedJacobian

/-! The signed relative pairing for any regular lift, also at critical points. -/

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

open SmoothCurves
open WP.V5.Local.BorderedSource WP.V5.BoundaryRelabelProposal

local notation "P₀" => actualWPPeripheral g n hr
local notation "D₀" => actualWPPants g n hr

variable (F₀ : ClassicalFNCoordinates (actualWPPants g n hr) L)
  {r : RealModel (WP.dimension g n) → MarkedRepresentation (actualWPPeripheral g n hr) L}

local notation "Z₁" => BorderedWP.toMarkedClass ∘ r
local notation "A₀" => intrinsicFN F₀

theorem critical_surface (hd : d₀ = 1) (hu : Regular r x)
    (R : Cut (D₀) j) (hp : ∀ b ∈ ends R, Peripheral (P₀) b)
    (hf : ¬Function.Injective (fderiv ℝ (coords (A₀) ∘ (Z₁)) x)) (v w : V) :
    surfaceFunctional hu R hp w v = 0 := by
  rw [Function.Injective] at hf
  push Not at hf
  obtain ⟨a, b, he, hn⟩ := hf
  have hz : fderiv ℝ (coords (A₀) ∘ (Z₁)) x (a - b) = 0 :=
    (map_sub _ _ _).trans (sub_eq_zero.mpr he)
  obtain ⟨X, hX⟩ := coordinate_kernel F₀ hd hu j _ hz
  apply skew_plane hd (surfaceFunctional hu R hp)
    (fun u t => surface_skew hu R hp t u) (sub_ne_zero.mpr hn) _ w v
  intro t
  change pairing R _ (velocity hu (a - b)) (velocity hu t) (peripheral_ends hu t R hp).choose = 0
  rw [hX, pairing_left R (velocity_cocycle hu t) (peripheral_ends hu t R hp).choose_spec]

theorem single_surface (hd : d₀ = 1) (hu : Regular r x)
    (R : Cut (D₀) j) (hp : ∀ b ∈ ends R, Peripheral (P₀) b) (v w : V) :
    cuffPairing (A₀) (Z₁) x v w = surfaceFunctional hu R hp w v := by
  by_cases hf : Function.Injective (fderiv ℝ (coords (A₀) ∘ (Z₁)) x)
  · let C := actualBorderedInversePrecompositionAction (P₀) L (actualGeometricMarkingGroup (P₀))
    let _ := C.action
    obtain ⟨γ, hγ, hs, hc⟩ := marked_twist_lift F₀ C 1 (represented_raw hu) hf j
    have he : BorderedWP.move (P₀) L C 1 ∘ (Z₁) = (Z₁) := funext fun z => one_smul _ _
    rw [he] at hc
    exact cuff_surface F₀ hd hu R hp hγ hs hc v w
  have hm := (intrinsic_regular F₀ (represented_raw hu)).differentiableAt one_ne_zero
  rw [cuff_rank_drop _ hd hm hf, critical_surface F₀ hd hu R hp hf]

local notation "e₀" => horizontal (WP.dimension g n)
local notation "r₀" => SmoothCurves.rotation (WP.dimension g n) (horizontal (WP.dimension g n))

theorem jacobian_surface (hd : d₀ = 1) (hu : Regular r x)
    (R : Cut (D₀) j) (hp : ∀ b ∈ ends R, Peripheral (P₀) b) :
    fnJacobian (A₀) (Z₁) x = surfaceFunctional hu R hp r₀ e₀ :=
  single_surface F₀ hd hu R hp _ _

end Physical.Holonomy.Goldman.Periods

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
