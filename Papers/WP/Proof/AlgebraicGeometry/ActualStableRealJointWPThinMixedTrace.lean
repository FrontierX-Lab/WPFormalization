import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPThinMixedLift

/-! Control the trace in the mixed marked representation for every short neck. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open WP.External.TopPairing (insertionCoeff)

namespace Sparse

variable (P : PsiTheory)

open scoped UpperHalfPlane MatrixGroups
open WP.Geometry.HyperbolicCollar WP.Geometry.HyperbolicGaussBonnet
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicMargulis
open WP.Geometry.HyperbolicModel.Axial.AxisClassification
open WP.Geometry.HyperbolicGaps.Normal OrderTrace WP.Geometry.HyperbolicGaps.Normal.BasedPair
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.FN WP.V5.Local.Joint
open WP.V5.Stage1 WP.V5.Stage1.CoherentLift WP.V5.GenuineChildCut
open WP.V5.Local.WPSource WP.V5.Local.WeilPetersson WP.V5.Local.BorderedSource
open WP.V5.Local.BorderedWP Physical.Holonomy.Goldman.Periods.Filling
open ShortExit

namespace Mixed

variable {n : ℕ} {R : CofiniteSurfaceGroup} {Q : PeripheralSystem R.val n}
    {L : Fin n → ℝ} (ρ : BorderedWP.MarkedRepresentation Q L)

local notation "Λ" => BorderedWP.markedImage ρ
local notation "Δ" => linearGroup Λ
local notation "C" => classicalLift (Deck Λ) (And.right (Subtype.property Λ))
local notation "SL₂" => SL(2, ℝ)

open Axial Axial.Classification

def short (a : Deck R.val) : Prop :=
  0 < physicalLength (ρ.val.hom a) ∧ physicalLength (ρ.val.hom a) ≤ ShortExit.bound

theorem axial (a : Deck R.val) (hp : 0 < physicalLength (ρ.val.hom a)) :
    2 < |Matrix.trace (lift ρ a).val.val| := by
  let A := (lift ρ a).val
  have he : physicalLength (ρ.val.hom a) = translationLength A := by
    unfold physicalLength translationLength
    simp only [A,lift_smul]
  rw [he] at hp
  change 2 < |Matrix.trace A.val|
  by_contra! h₀
  rcases h₀.lt_or_eq with h₁|h₂
  · obtain ⟨z,hz⟩ := exists_fixedPoint_of_abs_trace_lt_two A h₁
    have hz' := translationLength_le_displacement A z
    rw [hz,dist_self] at hz'
    exact hp.not_ge hz'
  rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 2)).mp h₂ with h₃|h₃
  · obtain ⟨z,hz⟩ := exists_small_displacement_of_trace_two A h₃ _ hp
    exact hz.not_ge (translationLength_le_displacement A z)
  have hn : Matrix.trace (-A).val = 2 := by simpa using congrArg Neg.neg h₃
  obtain ⟨z,hz⟩ := exists_small_displacement_of_trace_two (-A) hn _ hp
  rw [neg_smul] at hz
  exact hz.not_ge (translationLength_le_displacement A z)

theorem below {a : Deck R.val} (h : short ρ a) :
    2 < |Matrix.trace (lift ρ a).val.val| ∧ |Matrix.trace (lift ρ a).val.val| ≤ 41 / 20 := by
  obtain ⟨hp,hu⟩ := h
  have ht := axial ρ a hp
  have he : physicalLength (ρ.val.hom a) = translationLength (lift ρ a).val := by
    unfold physicalLength translationLength
    simp only [lift_smul]
  rw [he,translationLength_eq_traceLength _ ht] at hp hu
  refine ⟨ht,?_⟩
  rw [← cosh_traceLength _ ht]
  have hq : traceLength (lift ρ a).val / 2 ≤ Real.arcosh (41 / 40) := by
    unfold ShortExit.bound at hu
    linarith
  have hh := Real.cosh_strictMonoOn.monotoneOn (Set.mem_Ici.mpr (half_pos hp).le)
    (Set.mem_Ici.mpr ((half_pos hp).le.trans hq)) hq
  rw [Real.cosh_arcosh (by norm_num)] at hh
  linarith

end Mixed

end Sparse

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
