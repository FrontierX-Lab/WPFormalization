import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanConstantTurn

/-! Twist corrections in the fixed length frame of the initial marked representation. -/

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

open Observation
local notation "Λ" => (Fin (WP.dimension g n) → ℝ)
local notation "Ix" => Fin (WP.dimension g n)

def shear (D : ReferencePants G P g) (u : V → Raw) (x : V)
    (t : V → Λ) (v w : V) (i : Ix) :=
  fderiv ℝ (cuff D i ∘ (toMarkedClass ∘ u)) x v * fderiv ℝ (fun z => t z i) x w -
    fderiv ℝ (cuff D i ∘ (toMarkedClass ∘ u)) x w * fderiv ℝ (fun z => t z i) x v

theorem shear_shift {y : V → Raw} {s : V → Λ}
    (he : ∀ z, toMarkedClass (y z) = shift F (toMarkedClass (u z)) (s z))
    (t : V → Λ) (v w : V) (i : Ix) : shear D y x t v w i = shear D u x t v w i := by
  have ha : cuff D i ∘ (toMarkedClass ∘ y) = cuff D i ∘ (toMarkedClass ∘ u) := by
    funext z
    simp only [Function.comp_apply, he, ← chart_length F, shift_chart]
  rw [shear, shear, ha]

theorem centred_shear (e : MulAut (Deck G.val))
    (κ : Raw → Raw)
    (hκ : ∀ (r : Raw) b,
      (κ r).val.hom b = WP.V5.Local.ConformalWitness.ScreenedFiniteCap.reflectingPSL
        (r.val.hom (e b)))
    (h : Reflection.CuffReversal D e) (v w : V) :
    cuffPairing (Reflection.centredFN F e κ hκ) (Z₀) x v w =
      -∑ i, shear D u x (fun z => Reflection.halfGap F e κ hκ ((Z₀) z)) v w i := by
  have ha (q : V) (i : Ix) :
      angleVelocity (Reflection.centredFN F e κ hκ) (Z₀) x q i =
        -fderiv ℝ (fun z => Reflection.halfGap F e κ hκ ((Z₀) z) i) x q := by
    unfold angleVelocity
    simp only [Reflection.centred_raw F e κ hκ h, Pi.neg_apply]
    change fderiv ℝ (-(fun z => Reflection.halfGap F e κ hκ ((Z₀) z) i)) x q = _
    rw [fderiv_neg, neg_apply]
  rw [cuffPairing, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [ha, ha, shear]
  ring

end Physical.Holonomy.Goldman.Periods

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
