import Papers.WP.Proof.Geometry.ActualPantsGeneratingPair.FigureEight
import Papers.WP.Proof.Spectral.Funnel.Cuffs.FreeCuffPrimitivity
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.MarkedOrientedDictionary

/-! The two exact oriented waist classes have original length s. Every
other primitive Euler factor is indexed by the fixed zero-waist catalogue. -/

noncomputable section
set_option autoImplicit false

open Set Metric Topology
open scoped MatrixGroups UpperHalfPlane NNReal

namespace WP.V5.Spectral.SchulzeExact

open WP.V5.Task2.CriticalMoving
open WP.V5.Spectral.FunnelPingPongProof WP.V5.Spectral.FunnelWaistBorel
open WP.V5.Spectral.PrimitiveBlocks WP.V5.Spectral.FunnelWordProof
open WP.V5.Spectral.FunnelCuffProof WP.V5.Stage1.PantsGeneratingPair
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.Axial
open WP.Geometry.HyperbolicModel.Axial.Classification

def pinchingClass (b : Bool) : WordClass := ConjClasses.mk (markedUnitBlock b)

private theorem markedUnitBlock_exponent (b : Bool) :
    ((exponentSum true) (markedUnitBlock b)).toAdd = (if b then 1 else -1 : ℤ) := by
  unfold markedUnitBlock blockElement
  rw [map_mul,map_zpow,map_zpow,toAdd_mul,toAdd_zpow,toAdd_zpow]
  cases b <;> norm_num [exponentSum]

theorem markedUnitBlock_noPower (b : Bool) : NoPower (markedUnitBlock b) := by
  apply (unit_exponent_primitive (exponentSum true) _ ?_).2
  rw [markedUnitBlock_exponent]
  cases b <;> norm_num

theorem pinchingClass_injective : Function.Injective pinchingClass := by
  intro b c h
  have hc := ConjClasses.mk_eq_mk_iff_isConj.mp h
  have he := isConj_iff_eq.mp ((exponentSum true).map_isConj hc)
  have ha := congrArg Multiplicative.toAdd he
  rw [markedUnitBlock_exponent,markedUnitBlock_exponent] at ha
  cases b <;> cases c <;> simp_all

private theorem sourceHom_markedUnitBlock (w : ℝ) (b : Bool) :
    sourceHom w (markedUnitBlock b) =
      blockElement (parabolicA w) (parabolicB w)
        ((if b then 1 else -1 : ℤ),(if b then 1 else -1 : ℤ)) := by
  unfold markedUnitBlock blockElement
  rw [map_mul,map_zpow,map_zpow]
  simp only [sourceHom,FreeGroup.lift_apply_of,sourceGenerator,Bool.false_eq_true,ite_false,ite_true]

theorem markedUnitBlock_trace (s : ℝ) (b : Bool) :
    Matrix.trace (wordMatrix s (markedUnitBlock b)).val = -(2 * Real.cosh (s / 2)) := by
  change Matrix.trace (sourceHom (2 * Real.cosh (s / 4)) (markedUnitBlock b)).val = _
  rw [sourceHom_markedUnitBlock]
  let w := 2 * Real.cosh (s / 4)
  have hw : w ^ 2 = 2 + 2 * Real.cosh (s / 2) := source_waist_parameter_sq s
  change Matrix.trace (blockElement (parabolicA w) (parabolicB w) _).val = _
  have h (m : ℤ) (hm : m = 1 ∨ m = -1) :
      Matrix.trace (blockElement (parabolicA w) (parabolicB w) (m,m)).val = 2 - w ^ 2 := by
    rcases hm with rfl | rfl <;>
      rw [blockElement,parabolicA_zpow,parabolicB_zpow,
        Matrix.SpecialLinearGroup.coe_mul,Matrix.trace_fin_two] <;>
      norm_num [parabolicA,parabolicB,Matrix.mul_apply,Fin.sum_univ_two] <;> ring
  rw [h _ (by cases b <;> simp)]
  linarith only [hw]

theorem markedUnitBlock_hyperbolic_iff (s : ℝ≥0) (b : Bool) :
    2 < |Matrix.trace (wordMatrix (s : ℝ) (markedUnitBlock b)).val| ↔ s ≠ 0 := by
  rw [markedUnitBlock_trace,abs_neg,abs_of_pos (by positivity)]
  constructor
  · intro h hs
    simp [hs] at h
  · intro hs
    have hn : (s : ℝ) ≠ 0 := by exact_mod_cast hs
    have hc := Real.one_lt_cosh.mpr (div_ne_zero hn (by norm_num : (2 : ℝ) ≠ 0))
    linarith only [hc]

theorem pinchingClass_length (s : ℝ≥0) (b : Bool) :
    classLength (s : ℝ) (pinchingClass b) = (s : ℝ) := by
  unfold classLength pinchingClass
  rw [wordLength_isConj _ (classWord_mk_isConj (markedUnitBlock b))]
  rw [wordLength,traceLength,markedUnitBlock_trace,abs_neg,abs_of_pos (by positivity)]
  rw [mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0),
    Real.arcosh_cosh (by positivity)]
  ring

theorem pinchingClass_active_iff (s : ℝ≥0) (b : Bool) :
    Active (s : ℝ) (pinchingClass b) ↔ s ≠ 0 := by
  unfold Active pinchingClass
  rw [noPower_isConj (classWord_mk_isConj (markedUnitBlock b)),
    wordTrace_isConj _ (classWord_mk_isConj (markedUnitBlock b)),
    markedUnitBlock_hyperbolic_iff]
  exact and_iff_right (markedUnitBlock_noPower b)

theorem marked_active_iff (s : ℝ≥0) (C : WordClass) :
    Active (s : ℝ) C ↔ Active 0 C ∨ s ≠ 0 ∧ ∃ b : Bool, C = pinchingClass b := by
  by_cases h : ∃ b : Bool, C = pinchingClass b
  · obtain ⟨b,rfl⟩ := h
    rw [pinchingClass_active_iff]
    have h0 : ¬Active 0 (pinchingClass b) := by
      intro hz
      exact ((pinchingClass_active_iff 0 b).mp hz) rfl
    constructor
    · exact fun hs => Or.inr ⟨hs,b,rfl⟩
    · rintro (hz | ⟨hs,_⟩)
      · exact (h0 hz).elim
      · exact hs
  · by_cases hp : NoPower (classWord C)
    · have hu (b : Bool) : ¬IsConj (classWord C) (markedUnitBlock b) := by
        intro hc
        have hh := ConjClasses.mk_eq_mk_iff_isConj.mpr hc
        rw [classWord_class] at hh
        exact h ⟨b,hh⟩
      simp only [Active,hp,true_and,h,and_false,or_false]
      exact marked_hyperbolic_iff_zero _ hp hu s
    · simp [Active,hp,h]

/-- All retained marked classes with original length at most T for any
nonnegative waist lie in one finite catalogue. -/
theorem finite_retained_short_marked_classes (T : ℝ) :
    ({C : WordClass | Active 0 C ∧ ∃ s : ℝ≥0, classLength (s : ℝ) C ≤ T} :
      Set WordClass).Finite := by
  obtain ⟨R,_,hR⟩ := exists_compactOrbitSectorRadius
  obtain ⟨B,hB,hCode⟩ := finite_compact_axis_marked_code R T
  apply (hB.image ConjClasses.mk).subset
  rintro C ⟨h0,s,hT⟩
  have hActive : Active (s : ℝ) C := (marked_active_iff s C).mpr (Or.inl h0)
  have hNotWaist (b : Bool) : ¬IsConj (classWord C) (markedUnitBlock b) := by
    intro hConj
    have he := ConjClasses.mk_eq_mk_iff_isConj.mpr hConj
    rw [classWord_class] at he
    change C = pinchingClass b at he
    exact ((pinchingClass_active_iff 0 b).mp (he ▸ h0)) rfl
  obtain ⟨x,hConj,hAxis⟩ := marked_hyperbolic_compact_conjugate hR s (classWord C)
    hActive.1 hNotWaist hActive.2
  have hLen := (wordLength_isConj _ hConj).symm.trans_le hT
  have he := ConjClasses.mk_eq_mk_iff_isConj.mpr hConj
  rw [classWord_class] at he
  exact ⟨x,hCode s x hAxis hLen,he.symm⟩

/-- Removing the two waist orientations gives one positive period bound
throughout each compact parameter interval, including its zero endpoint. -/
theorem retained_marked_period_lower_bound (S : ℝ≥0) :
    ∃ e > (0 : ℝ), ∀ s ≤ S, ∀ C : WordClass, Active 0 C → e ≤ classLength (s : ℝ) C := by
  let J := Icc (0 : ℝ≥0) S
  let F : Set WordClass := {C | Active 0 C ∧ ∃ s : ℝ≥0, classLength (s : ℝ) C ≤ 1}
  let f (C : WordClass) (s : ℝ≥0) := classLength (s : ℝ) C
  let L : Set ℝ := {1} ∪ ⋃ C ∈ F, f C '' J
  have hF : F.Finite := finite_retained_short_marked_classes 1
  have hComp : IsCompact L := isCompact_singleton.union (hF.isCompact_biUnion fun C _ =>
    isCompact_Icc.image (marked_length_continuous (classWord C)))
  have hL : ∀ x ∈ L, 0 < x := by
    intro x hx
    rcases hx with hx | hx
    · simpa only [Set.mem_singleton_iff.mp hx] using (zero_lt_one : (0 : ℝ) < 1)
    · obtain ⟨C,hC,s,_,rfl⟩ := mem_iUnion₂.mp hx
      have hA : Active (s : ℝ) C := (marked_active_iff s C).mpr (Or.inl hC.1)
      exact traceLength_pos _ hA.2
  obtain ⟨e,he⟩ := hComp.exists_isLeast ⟨1,Or.inl (mem_singleton 1)⟩
  refine ⟨e,hL e he.1,?_⟩
  intro s hs C hC
  by_cases h : f C s ≤ 1
  · exact he.2 (Or.inr (mem_iUnion₂.mpr ⟨C,⟨hC,s,h⟩,s,⟨zero_le,hs⟩,rfl⟩))
  · exact (he.2 (Or.inl (mem_singleton 1))).trans (le_of_lt (lt_of_not_ge h))

end WP.V5.Spectral.SchulzeExact
