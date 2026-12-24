import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPShortOnePeriod
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckLength
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSphereMarkedCuspPeriod

/-! A short pair of punctures determines its orbit by the unit cusp period. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open scoped UpperHalfPlane MatrixGroups

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.ShortExit

open WP.Geometry.HyperbolicCollar WP.Geometry.HyperbolicGaussBonnet
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicMargulis
open WP.Geometry.HyperbolicModel.Axial.AxisClassification
open WP.Geometry.HyperbolicGaps.Normal OrderTrace
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.FN WP.V5.Local.Joint
open WP.V5.Stage1 WP.V5.Stage1.CoherentLift
open WP.V5.Local.BorderedWP WP.V5.GenuineChildCut

local notation "M" => SL(2, ℝ)
variable {Γ : Subgroup SL(2, ℝ)} {a b d : Γ} {P A B : SL(2, ℝ)}


open ComplexEtale ComplexEtale.Forget

open WP.V5.Local.WPSource WP.V5.Local.WeilPetersson WP.Geometry.HyperbolicModel.Axial
open WP.Geometry.HyperbolicModel.Axial.Classification
open Physical.Holonomy.Goldman.Periods.Filling Surface.Realizable
open WP.V5.Local.BorderedSource
open WP.Geometry.HyperbolicGaps.Normal.BasedPair
variable {g n : ℕ} (hr : 2 < 2 * g + n)
local notation "h₁" => Collision.stable_succ hr
local notation "R₁" => actualWPReference g (n + 1) h₁
local notation "P₁" => actualWPPeripheral g (n + 1) h₁
local notation "D₁" => Deck (Subtype.val (R₁))
variable (ρ : BorderedWP.MarkedRepresentation
    (actualWPPeripheral g (n + 1) (Collision.stable_succ hr)) 0)
local notation "Δ" => linearGroup (markedImage ρ)
local notation "L" => Surface.Realizable.lift ρ


def bound := 2 * Real.arcosh (41 / 40)

theorem bound_pos : 0 < bound := mul_pos two_pos (Real.arcosh_pos (by norm_num))

theorem below (x : D₁) (hp : 0 < physicalLength (ρ.val.hom x))
    (hu : physicalLength (ρ.val.hom x) ≤ bound) :
    2 < |Matrix.trace (L x).val.val| ∧ |Matrix.trace (L x).val.val| ≤ 41 / 20 := by
  have ht := (realize_length hr ρ x hp).1
  have he : physicalLength (ρ.val.hom x) = translationLength (L x).val := by
    unfold physicalLength translationLength
    simp only [lift_smul]
  rw [he,translationLength_eq_traceLength _ ht] at hp hu
  refine ⟨ht,?_⟩
  rw [← cosh_traceLength _ ht]
  have hq : traceLength (L x).val / 2 ≤ Real.arcosh (41 / 40) := by
    unfold bound at hu
    linarith
  have hh := Real.cosh_strictMonoOn.monotoneOn (Set.mem_Ici.mpr (half_pos hp).le)
    (Set.mem_Ici.mpr ((half_pos hp).le.trans hq)) hq
  rw [Real.cosh_arcosh (by norm_num)] at hh
  linarith

theorem root_frame (i : Fin (n + 1)) :
    (L ((P₁).generator i)) ∈ primitiveParabolics (Δ) ∧
      ∃ U : M, Reads U (L ((P₁).generator i)) (unipotent 1) := by
  have ht := positive_orientation ρ (actualWPStableFN g (n + 1) h₁ 0 (fun _ => le_rfl))
    (actualWPPeripheral_positive g (n + 1) h₁) i
  rw [← word_deck] at ht
  exact ⟨(word ρ i).property,positiveParabolicPSL_unit_frame _ ht⟩

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.ShortExit
