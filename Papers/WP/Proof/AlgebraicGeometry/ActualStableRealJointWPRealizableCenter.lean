import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanUniformizedPullback
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPRealizableDensity

/-! A common centered chart computes the cuff pairings of all local lifts. -/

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

namespace Surface

open Physical Physical.SmoothCurves Physical.Holonomy Physical.Holonomy.Goldman
open Physical.Holonomy.Goldman.Periods
open Pieces Pieces.Moving.FibreIntegral Physical.Liouville BorderedWP Origin
open scoped Matrix.Norms.Elementwise

variable {g n : ℕ}
local notation "d₀" => WP.dimension g n
local notation "V" => RealModel (WP.dimension g n)

open WP.V5.Local.BorderedSource WP.V5.BoundaryRelabelProposal
variable (h : 2 < 2 * g + n)
local notation "Pₙ" => actualWPPeripheral g n h
local notation "Cₙ" => actualBorderedInversePrecompositionAction (Pₙ) 0
  (actualGeometricMarkingGroup (Pₙ))
local notation "Dₙ" => actualWPPants g n h
local notation "Fₙ" => actualWPStableFN g n h 0 (fun _ => le_rfl)
local notation "Iₙ" => Index (families h)
local notation "Raw" => BorderedWP.MarkedRepresentation (Pₙ) 0
local notation "Yₙ" i:max z:max => Pieces.curve (domains h) i (complexify (WP.dimension g n) z)

open WP.V5.Local.ConformalWitness.ScreenedFiniteCap
open Reflection Filling.Developing.Mirror

theorem common_center (j : Fin d₀) (R : Cut (Dₙ) j)
    (hp : ∀ a ∈ ends R, ForwardEnd (Pₙ) a) (hl : (ends R).length = n) :
    ∃ F : ClassicalFNCoordinates (Dₙ) 0,
      ∀ (u t : V → Raw) (x : V), Regular u x → ∀ ht : Regular t x,
        (∀ᶠ z in 𝓝 x, toModuli (u z) = toModuli (t z)) →
        ContDiffAt ℝ 1 (coords F ∘ toMarkedClass ∘ u) x ∧
        ∀ v w, cuffPairing F (toMarkedClass ∘ u) x v w =
          surfaceFunctional ht R (fun a ha => (hp a ha).peripheral) w v := by
  let _ := actual_marking_countable h
  obtain ⟨H,e,ho,hH,he,hr⟩ := cuff_reversal (Dₙ)
  let κ : Raw → Raw := fun r => ⟨_,reversal_admissible (Pₙ) H e hH ho he r⟩
  have hκ (r : Raw) (b) : (κ r).val.hom b = reflectingPSL (r.val.hom (e b)) := rfl
  choose A ha hc using fun k => marked_cut (Dₙ) k (actualWPPeripheral_positive g n h)
  refine ⟨centredFN (intrinsicFN (Fₙ)) e κ hκ,fun u t x hu ht hz =>
    ⟨centred_smooth (Fₙ) e κ hκ hr hu,fun v w => ?_⟩⟩
  refine (all_unique (Fₙ) (Cₙ) e κ hκ hr he A ha hc j hu ht hz v w).trans ?_
  refine (all_surface (Fₙ) e κ hκ hr he A ha hc (j := j) ht v w).trans ?_
  by_cases hn : n = 0
  · exact closed_recut hn ht (A j) (ha j) (hc j) R hp hl v w
  exact pointed_recut (Nat.pos_of_ne_zero hn) ht (A j) (ha j) (hc j) R hp hl v w

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
