import Papers.WP.Proof.Geometry.ActualFilledNormal.LocalCollarReadout
import Papers.WP.Proof.Local.BallBorel.DisplacementRoots
import Papers.WP.Proof.Local.FullWindowGroups.ActualWindows
import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.SimpleWaistBorel
import Papers.WP.Proof.Geometry.CoherentSL.Restriction

/-! The original pointwise correction factor on the old surface is exactly
readable in an enlarged finite framed hyperbolic window. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
open Set Metric
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Spectral.GlobalCollarFactor
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource WP.V5.Local.Joint
open WP.V5.Local.BallBorel WP.V5.Local.BasedCarrier WP.V5.Local.WindowGroup
open WP.V5.Local.ConformalWitness.ScreenedFiniteCap WP.V5.Stage1.CoherentLift
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.Axial
open WP.V5.Spectral.ShortCollarSelection WP.V5.Spectral.CollarInflation

private theorem framed_displacement_le (a : PSL2) (z : ℍ) :
    displacement a ≤ 2 * dist UpperHalfPlane.I z + dist z (a • z) := by
  have h₁ := dist_triangle UpperHalfPlane.I z (a • UpperHalfPlane.I)
  have h₂ := dist_triangle z (a • z) (a • UpperHalfPlane.I)
  rw [(isometry_smul ℍ a).dist_eq, dist_comm z UpperHalfPlane.I] at h₂
  change dist UpperHalfPlane.I (a • UpperHalfPlane.I) ≤ _
  linarith

variable {Γ Δ : SurfaceGroup} {n m : ℕ}
  (C : LabelledCuspGeometry Γ n) (D : LabelledCuspGeometry Δ m)
local instance windowFirstDiscrete : DiscreteTopology C.lift.group := C.discrete
local instance windowFirstFree : IsCancelSMul C.lift.group ℍ := C.free
local instance windowSecondDiscrete : DiscreteTopology D.lift.group := D.discrete
local instance windowSecondFree : IsCancelSMul D.lift.group ℍ := D.free

private theorem globalFactor_eq_of_nontrivial_same_framed_window
    (N : ℕ) (hWindow : actualFullWindow Γ N = actualFullWindow Δ N)
    (z : ℍ) (hBudget : 2 * dist UpperHalfPlane.I z + 1/2 ≤ N)
    (hne : globalFactor C (OrbitSurface.projection C.lift.group z) ≠ 1) :
    globalFactor C (OrbitSurface.projection C.lift.group z) =
      globalFactor D (OrbitSurface.projection D.lift.group z) := by
  obtain ⟨A,hA,hPA,hLen,hWidth,hDisp⟩ := exists_visible_primitive_of_globalFactor_ne_one C z hne
  let a : PSL2 := (C.lift.equivalence A : PSL2)
  have hQa : (QuotientGroup.mk (A : SL(2,ℝ)) : PSL2) = a := C.lift.projects A
  have hAx : IsAxial a := hQa ▸ (isAxial_mk_iff (A : SL(2,ℝ))).mpr hA
  have haNe : a ≠ 1 := by
    intro he
    rw [he] at hAx
    obtain ⟨f,hf,P,hP,ht⟩ := hAx
    have ht' := ht 0
    rw [one_smul,zero_add] at ht'
    exact hP.ne' (hf.injective ht').symm
  have ha : IsPrimitiveIn Γ.val.group a :=
    (primitiveIn_iff (Deck Γ) C.lift A).mpr ⟨fun h => haNe (by simp [a,h]),hPA⟩
  have haSmall : displacement a ≤ N := by
    have hSmall := framed_displacement_le a z
    have hAct : a • z = (A : SL(2,ℝ)) • z := by rw [← hQa,mk_smul]
    rw [hAct] at hSmall
    linarith
  have hDeck (b : PSL2) : b ∈ Γ.val.group ∧ displacement b ≤ (N : ℝ) ↔
      b ∈ Δ.val.group ∧ displacement b ≤ (N : ℝ) := by
    rw [← mem_actualFullWindow Γ N b, ← mem_actualFullWindow Δ N b, hWindow]
  have ha' : IsPrimitiveIn Δ.val.group a := by
    refine ⟨((hDeck a).mp ⟨ha.1,haSmall⟩).1,haNe,?_⟩
    intro b hb k hk he
    let : DiscreteTopology Δ.val.group := Δ.property.1
    have hPow := point_displacement_le_positive_power Δ.val.group Δ.property.2 b hb k
      (by omega) UpperHalfPlane.I
    change displacement b ≤ displacement (b^k) at hPow
    rw [he] at hPow
    exact ha.2.2 b ((hDeck b).mpr ⟨hb,hPow.trans haSmall⟩).1 k hk he
  let B := D.lift.equivalence.symm (⟨a,ha'.1⟩ : Deck Δ)
  have hB' : (D.lift.equivalence B : PSL2) = a := by simp [B]
  have hQb : (QuotientGroup.mk (B : SL(2,ℝ)) : PSL2) = a := (D.lift.projects B).trans hB'
  have hB : 2 < |Matrix.trace (B : SL(2,ℝ)).val| :=
    (isAxial_mk_iff (B : SL(2,ℝ))).mp (hQb.symm ▸ hAx)
  have hPB := ((primitiveIn_iff (Deck Δ) D.lift B).mp (hB'.symm ▸ ha')).2
  have hSameAction (x : ℍ) : (A : SL(2,ℝ)) • x = (B : SL(2,ℝ)) • x := by
    rw [← mk_smul, hQa, ← hQb, mk_smul]
  have hSameLength : translationLength (A : SL(2,ℝ)) = translationLength (B : SL(2,ℝ)) := by
    unfold translationLength
    congr 1
    ext d
    simp only [mem_range,hSameAction]
  have hLenB : translationLength (B : SL(2,ℝ)) ≤ collarDelta := hSameLength ▸ hLen
  have hWidthB : visibleCircumference (translationLength (B : SL(2,ℝ)))
      (dist z ((B : SL(2,ℝ)) • z)) ≤ 6 * collarB := by
    rwa [← hSameLength, ← hSameAction z]
  have hFC := globalFactor_eq_of_visible_primitive C A hA hPA hLen z hWidth
  have hFD := globalFactor_eq_of_visible_primitive D B hB hPB hLenB z hWidthB
  dsimp only at hFC hFD
  rw [hFC,hFD,hSameLength,hSameAction z]

/-- On the whole visible old cover ball the true global collar factors are
identical for any two actual finite sources with the same framed window.
This also covers points where the actual collar modification is absent. -/
theorem globalFactor_eq_of_same_framed_window
    (N : ℕ) (hWindow : actualFullWindow Γ N = actualFullWindow Δ N)
    (z : ℍ) (hBudget : 2 * dist UpperHalfPlane.I z + 1/2 ≤ N) :
    globalFactor C (OrbitSurface.projection C.lift.group z) =
      globalFactor D (OrbitSurface.projection D.lift.group z) := by
  by_cases hC : globalFactor C (OrbitSurface.projection C.lift.group z) = 1
  · by_cases hD : globalFactor D (OrbitSurface.projection D.lift.group z) = 1
    · exact hC.trans hD.symm
    · exact (globalFactor_eq_of_nontrivial_same_framed_window D C N hWindow.symm z hBudget hD).symm
  · exact globalFactor_eq_of_nontrivial_same_framed_window C D N hWindow z hBudget hC

end WP.V5.Spectral.GlobalCollarFactor
