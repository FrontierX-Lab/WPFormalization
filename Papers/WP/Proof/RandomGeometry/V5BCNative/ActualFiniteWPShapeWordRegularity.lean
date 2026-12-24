import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualFiniteWPCommonMarkedContinuity
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Papers.WP.Proof.Local.T0.PSLPositiveFrame

/-! The actual fixed-shape words have smooth SL entries in the original
finite relative log-lambda coordinates. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open scoped MatrixGroups UpperHalfPlane
open WP.V5.Local WP.V5.Local.Representation WP.V5.RootedHolonomy.PositiveFrame
open WP.V5.Brownian.BC.Geometry

namespace WP.V5.Brownian.BC.FiniteForestGeometry

open Common VertexRoot SideDevelopment CyclicReroot FiniteForestCoding OpeningHead

private theorem contDiff_sl2_mul_entry {s : Shape} {A B : Coordinates s → SL(2, ℝ)}
    (hA : ∀ i j : Fin 2, ContDiff ℝ 1 (fun z => A z i j))
    (hB : ∀ i j : Fin 2, ContDiff ℝ 1 (fun z => B z i j)) (i j : Fin 2) :
    ContDiff ℝ 1 (fun z => (A z * B z) i j) := by
  convert ((hA i 0).mul (hB 0 j)).add ((hA i 1).mul (hB 1 j)) using 1
  funext z
  simp only [Matrix.SpecialLinearGroup.coe_mul,Matrix.mul_apply,
    Fin.sum_univ_two]

private theorem contDiff_sl2_inv_entry {s : Shape} {A : Coordinates s → SL(2, ℝ)}
    (hA : ∀ i j : Fin 2, ContDiff ℝ 1 (fun z => A z i j)) (i j : Fin 2) :
    ContDiff ℝ 1 (fun z => (A z)⁻¹ i j) := by
  simp only [Matrix.SpecialLinearGroup.SL2_inv_expl]
  fin_cases i <;> fin_cases j
  · exact hA 1 1
  · exact (hA 0 1).neg
  · exact (hA 1 0).neg
  · exact hA 0 0

private theorem contDiff_reversal_sl_entry {s : Shape} {f : Coordinates s → ℝ}
    (h : ContDiff ℝ 1 f) (i j : Fin 2) : ContDiff ℝ 1 (fun z => reversalSL (f z) i j) := by
  fin_cases i <;> fin_cases j
  · exact contDiff_const
  · exact (Real.contDiff_exp.comp (h.neg.div_const 2)).neg
  · exact Real.contDiff_exp.comp (h.div_const 2)
  · exact contDiff_const

private def fixedShapeDevelopingStepSL (j k : Fin 3) (c : ℝ) : SL(2, ℝ) :=
  (sideFrameSL k * reversalSL c * (sideFrameSL j)⁻¹)⁻¹

private theorem fixed_shape_developing_step_projects (j k : Fin 3) (c : ℝ) :
    project (fixedShapeDevelopingStepSL j k c) = developingStep j k c := by
  simp only [fixedShapeDevelopingStepSL,project.map_inv,project.map_mul,developingStep,seamMap]
  rfl

private theorem contDiff_fixed_shape_developing_step_entry {s : Shape}
    (j k : Fin 3) {f : Coordinates s → ℝ} (h : ContDiff ℝ 1 f) (i j' : Fin 2) :
    ContDiff ℝ 1 (fun z => fixedShapeDevelopingStepSL j k (f z) i j') := by
  apply contDiff_sl2_inv_entry
  apply contDiff_sl2_mul_entry _ (fun _ _ => contDiff_const)
  exact contDiff_sl2_mul_entry (fun _ _ => contDiff_const) (contDiff_reversal_sl_entry h)

private def actualFiniteShapeRelativeAddressSL (s : Shape) (z : Coordinates s) (p : List Bool) :
    SL(2, ℝ) :=
  p.reverseRecOn
    (fixedShapeDevelopingStepSL 0 0 (0 + actualFiniteShapeRelativeCentre s z [] 0))
    (fun q b a => a * fixedShapeDevelopingStepSL (childSide b) 0
      (actualFiniteShapeRelativeCentre s z q (childSide b) +
        actualFiniteShapeRelativeCentre s z (q ++ [b]) 0))

private theorem contDiff_shape_address_entry (s : Shape) (p : List Bool) (a b : Fin 2) :
    ContDiff ℝ 1 (fun z => actualFiniteShapeRelativeAddressSL s z p a b) := by
  induction p using List.reverseRecOn generalizing a b with
  | nil =>
    simp only [actualFiniteShapeRelativeAddressSL,List.reverseRecOn_nil]
    exact contDiff_fixed_shape_developing_step_entry 0 0
      (contDiff_const.add (contDiff_actual_finite_shape_relative_centre s [] 0)) a b
  | append_singleton p i ih =>
    simp only [actualFiniteShapeRelativeAddressSL,List.reverseRecOn_concat]
    exact contDiff_sl2_mul_entry ih (contDiff_fixed_shape_developing_step_entry (childSide i) 0
      ((contDiff_actual_finite_shape_relative_centre s p (childSide i)).add
        (contDiff_actual_finite_shape_relative_centre s (p ++ [i]) 0))) a b

private theorem shape_address_projects (s : Shape) (z : Coordinates s) (p : List Bool) :
    project (actualFiniteShapeRelativeAddressSL s z p) =
      actualFiniteShapeRelativeAddress s z p := by
  induction p using List.reverseRecOn with
  | nil =>
    simp only [actualFiniteShapeRelativeAddressSL,actualFiniteShapeRelativeAddress,
      List.reverseRecOn_nil,fixed_shape_developing_step_projects]
  | append_singleton p b ih =>
    simp only [actualFiniteShapeRelativeAddressSL,actualFiniteShapeRelativeAddress,
      List.reverseRecOn_concat,project.map_mul,fixed_shape_developing_step_projects] at ih ⊢
    rw [ih]

private def actualFiniteShapeRelativeFoldSL (s : Shape) (z : Coordinates s) (i : LeafIndex s) :
    SL(2, ℝ) :=
  let M := match vertexAddress s (vertexPartitionEquiv s (.inr i)) with
    | none => 1
    | some p => actualFiniteShapeRelativeAddressSL s z p
  M * leafTranslationSL * M⁻¹

private theorem shape_fold_projects (s : Shape) (z : Coordinates s) (i : LeafIndex s) :
    project (actualFiniteShapeRelativeFoldSL s z i) = actualFiniteShapeRelativeFold s z i := by
  unfold actualFiniteShapeRelativeFoldSL actualFiniteShapeRelativeFold
  cases vertexAddress s (vertexPartitionEquiv s (.inr i)) with
  | none => simp [leafTranslation]
  | some p =>
    change project (actualFiniteShapeRelativeAddressSL s z p * leafTranslationSL *
      (actualFiniteShapeRelativeAddressSL s z p)⁻¹) = _
    rw [project.map_mul,project.map_mul,project.map_inv,shape_address_projects]
    rfl

private theorem contDiff_shape_fold_entry (s : Shape) (i : LeafIndex s) (a b : Fin 2) :
    ContDiff ℝ 1 (fun z => actualFiniteShapeRelativeFoldSL s z i a b) := by
  unfold actualFiniteShapeRelativeFoldSL
  cases vertexAddress s (vertexPartitionEquiv s (.inr i)) with
  | none =>
    change ContDiff ℝ 1 (fun _ : Coordinates s =>
      ((1 : SL(2, ℝ)) * leafTranslationSL * (1 : SL(2, ℝ))⁻¹) a b)
    exact contDiff_const
  | some p =>
    have hA := contDiff_shape_address_entry s p
    have hB (i j : Fin 2) :
        ContDiff ℝ 1 (fun _ : Coordinates s => leafTranslationSL i j) := contDiff_const
    have hAB := contDiff_sl2_mul_entry hA hB
    exact contDiff_sl2_mul_entry hAB (contDiff_sl2_inv_entry hA) a b

/-- Every fixed based cusp word has a literal real lift over the full
finite relative coordinate space. -/
def actualFiniteShapeRelativeWordSL (s : Shape) (z : Coordinates s) (w : FreeGroup (LeafIndex s)) :
    SL(2, ℝ) := FreeGroup.lift (actualFiniteShapeRelativeFoldSL s z) w

theorem contDiff_actual_finite_shape_relative_word_entry (s : Shape)
    (w : FreeGroup (LeafIndex s)) (i j : Fin 2) :
    ContDiff ℝ 1 (fun z => actualFiniteShapeRelativeWordSL s z w i j) := by
  unfold actualFiniteShapeRelativeWordSL
  induction w using FreeGroup.induction_on generalizing i j with
  | one => simp only [map_one]; exact contDiff_const
  | of n => simp only [FreeGroup.lift_apply_of]; exact contDiff_shape_fold_entry s n i j
  | inv_of n _ =>
    simp only [map_inv,FreeGroup.lift_apply_of]
    exact contDiff_sl2_inv_entry (contDiff_shape_fold_entry s n) i j
  | mul a b ha hb =>
    simp only [map_mul]
    exact contDiff_sl2_mul_entry ha hb i j

/-- Evaluating the finite SL word on the actual physical relative
coordinates recovers the same original marked PSL word. -/
theorem actual_finite_shape_relative_word_projects (s : Shape) (x : Coordinates s)
    (hx : StrictAdmissible 0 s x) (R : FiniteRealization ⟨s, x⟩) (w : FreeGroup (LeafIndex s)) :
    project (actualFiniteShapeRelativeWordSL s (bcFiniteForestLogLambdaRatios s x) w) =
      (actualFiniteShapeWordEquiv x R w : PSL2) := by
  unfold actualFiniteShapeRelativeWordSL
  induction w using FreeGroup.induction_on with
  | one => simp
  | of i =>
    rw [FreeGroup.lift_apply_of,shape_fold_projects,
      actual_finite_shape_relative_fold_readout s x hx,actual_finite_shape_word_equiv_leaf]
    rfl
  | inv_of i h => simpa only [map_inv,Subgroup.coe_inv] using congrArg Inv.inv h
  | mul a b ha hb =>
    simpa only [map_mul,Subgroup.coe_mul] using congrArg₂ (· * ·) ha hb

/-- The original finite terminal SL word retains its actual positive parabolic conjugacy
through the full relative shape coordinates. -/
theorem actual_finite_shape_relative_leaf_sl_conjugate
    (s : Shape) (z : Coordinates s) (j : LeafIndex s) :
    ∃ Q : SL(2, ℝ), actualFiniteShapeRelativeWordSL s z (FreeGroup.of j) =
      Q * leafTranslationSL * Q⁻¹ := by
  rw [actualFiniteShapeRelativeWordSL,FreeGroup.lift_apply_of]
  unfold actualFiniteShapeRelativeFoldSL
  exact ⟨_,rfl⟩

/-- The artificial incoming root generator is the literal same positive translation. -/
theorem actual_finite_shape_relative_root_sl (s : Shape) (z : Coordinates s) :
    actualFiniteShapeRelativeWordSL s z (FreeGroup.of (.inl ())) = leafTranslationSL := by
  rw [actualFiniteShapeRelativeWordSL,FreeGroup.lift_apply_of]
  change (1 : SL(2, ℝ)) * leafTranslationSL * (1 : SL(2, ℝ))⁻¹ = _
  simp

end WP.V5.Brownian.BC.FiniteForestGeometry
