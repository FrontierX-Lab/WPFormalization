import Papers.WP.Proof.Local.WeilPetersson.ActualOriginalLabelledCuspSource
import Papers.WP.Proof.Local.BorderedSource.ReferenceCurveStabilizer

/-! The actual reference labels may be oriented positively in place:
each generator is retained or inverted at its own original index, and all
original reference cuff axes and underlying cut geometry are retained. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Filter Function
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Local.WPSource

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint
open WP.V5.Local.BorderedSource
open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicMargulis
open WP.Geometry.HyperbolicModel.Axial.AxisClassification

local notation "q" => (QuotientGroup.mk' _ : SL(2, ℝ) →* PSL2)

private theorem parabolic_positive_exponent {a : PSL2} (h : IsParabolicPSL a) :
    ∃ s : ℤ, (s = 1 ∨ s = -1) ∧ PositiveParabolicPSL (a ^ s) := by
  obtain ⟨C,_,hC⟩ := actual_parabolic_unit_frame_continuous_locally
    (A := fun _ : Unit => a) (x := ()) continuousAt_const (fun _ => h)
  obtain ⟨e,he,hE⟩ := hC.self_of_nhds
  have he' : e = 1 ∨ e = -1 := sq_eq_one_iff.mp (by rw [← sq_abs e,he,one_pow])
  rcases he' with rfl | rfl
  · refine ⟨1,Or.inl rfl,?_⟩
    rw [zpow_one]
    exact isConj_iff.mpr ⟨q (C ()),hE.symm⟩
  · refine ⟨-1,Or.inr rfl,?_⟩
    have hU : (unipotent (-1))⁻¹ = unipotent 1 := by
      apply Subtype.ext
      change Matrix.adjugate (unipotent (-1)).val = (unipotent 1).val
      ext i j
      fin_cases i <;> fin_cases j <;> norm_num [Matrix.adjugate_fin_two, unipotent]
    rw [zpow_neg_one]
    apply isConj_iff.mpr
    refine ⟨q (C ()),?_⟩
    have hQuot : (q (unipotent (-1)))⁻¹ = q (unipotent 1) :=
      ((q).map_inv _).symm.trans (congrArg q hU)
    rw [hE, mul_inv_rev, mul_inv_rev, inv_inv, hQuot, mul_assoc]

variable {R : CofiniteSurfaceGroup} {n g : ℕ}

/-- A literal orientation choice within each actual cyclic peripheral group
retains exactly the original labelled ends and every parabolic power. -/
theorem exists_actual_positive_peripheral_system (P : PeripheralSystem R.val n) :
    ∃ Q : PeripheralSystem R.val n, ∀ i,
      (Q.generator i = P.generator i ∨ Q.generator i = (P.generator i)⁻¹) ∧
        PositiveParabolicPSL (Q.generator i : PSL2) := by
  choose s hs hPos using fun i => parabolic_positive_exponent (P.parabolic i)
  let a (i : Fin n) := (P.generator i) ^ s i
  have hNonzero (i : Fin n) : s i ≠ 0 := by rcases hs i with h | h <;> norm_num [h]
  have hSquare (i : Fin n) : s i * s i = 1 := by rcases hs i with h | h <;> norm_num [h]
  have hGen (i : Fin n) : a i = P.generator i ∨ a i = (P.generator i)⁻¹ := by
    rcases hs i with h | h
    · exact Or.inl (by simp [a,h])
    · exact Or.inr (by simp [a,h])
  have hClass (i : Fin n) : pslConjugateOrInverse (P.generator i) (a i) := by
    refine ⟨1,?_⟩
    simpa only [one_mul,inv_one,mul_one] using hGen i
  have hOldPower (i : Fin n) (k : ℤ) :
      (P.generator i) ^ k = (a i) ^ (s i*k) := by
    simp only [a,← zpow_mul,← mul_assoc,hSquare,one_mul]
  have hNewPower (i : Fin n) (k : ℤ) :
      (a i) ^ k = (P.generator i) ^ (s i*k) := zpow_mul _ _ _ |>.symm
  let Q : PeripheralSystem R.val n := {
    generator := a
    parabolic := fun i => (P.complete (a i)).mpr
      ⟨i,1,s i,hNonzero i,by simp [a]⟩
    primitive := fun i => by
      rcases hGen i with h | h
      · rw [h]
        exact P.primitive i
      · rw [h]
        exact ⟨inv_ne_one.mpr (P.primitive i).1,
          primitive_inverse _ (P.primitive i).2⟩
    distinct := fun i j hij h =>
      P.distinct i j hij (pslConjugateOrInverse_equivalence.trans (hClass i)
        (pslConjugateOrInverse_equivalence.trans h
          (pslConjugateOrInverse_equivalence.symm (hClass j))))
    complete := fun b => (P.complete b).trans (by
      constructor
      · rintro ⟨i,c,k,hk,hb⟩
        exact ⟨i,c,s i*k,mul_ne_zero (hNonzero i) hk,by rw [← hOldPower]; exact hb⟩
      · rintro ⟨i,c,k,hk,hb⟩
        exact ⟨i,c,s i*k,mul_ne_zero (hNonzero i) hk,by rw [← hNewPower]; exact hb⟩)
    }
  refine ⟨Q,fun i => ⟨hGen i,?_⟩⟩
  change PositiveParabolicPSL ((a i : Deck R.val) : PSL2)
  simpa only [a,Subgroup.coe_zpow] using hPos i

/-- The positive cusp labels use the very same original reference curves,
complementary components and cutting presentations. -/
theorem exists_actual_positive_labelled_reference_pants
    {P : PeripheralSystem R.val n} (D : ReferencePants R P g) :
    ∃ (Q : PeripheralSystem R.val n) (E : ReferencePants R Q g),
      E.axis = D.axis ∧ ∀ i, PositiveParabolicPSL (Q.generator i : PSL2) := by
  obtain ⟨Q,hQ⟩ := exists_actual_positive_peripheral_system P
  exact ⟨Q,⟨D.stable,D.axis,D.simple,D.disjoint,D.componentCount,D.componentTopology,
    D.sides,D.presentation⟩,rfl,fun i => (hQ i).2⟩

end WP.V5.Local.WPSource
