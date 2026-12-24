import Papers.WP.Proof.Local.Representation.PSLAction
import Mathlib.MeasureTheory.Group.ModularCharacter
import Mathlib.GroupTheory.Abelianization.Defs
import Mathlib.Algebra.Group.Units.Hom

noncomputable section
set_option autoImplicit false
open MeasureTheory
open scoped MatrixGroups NNReal
namespace WP.V5.Local.FrameRight
open WP.V5.Local WP.V5.Local.Representation

/-- The actual PSL2 modular character is trivial: SL2(R) is perfect and
its quotient has no nontrivial character into a commutative group. -/
theorem psl_modularCharacter_eq_one (g : PSL2) :
    Measure.modularCharacterFun g = 1 := by
  let f : SL(2, ℝ) →* ℝ≥0ˣ :=
    Measure.modularCharacter.toHomUnits.comp
      (QuotientGroup.mk' (Subgroup.center SL(2, ℝ)))
  have hperfect : commutator SL(2, ℝ) = ⊤ :=
    Matrix.SL2.commutator_eq_top (a := (2 : ℝ)) (by norm_num) (by norm_num)
  have hf (a : SL(2, ℝ)) : f a = 1 := by
    apply MonoidHom.mem_ker.mp
    exact Abelianization.commutator_subset_ker f (by rw [hperfect]; trivial)
  obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective g
  exact congrArg (fun u : ℝ≥0ˣ => (u : ℝ≥0)) (hf a)

/-- Every genuine Haar measure on this literal PSL2 is right invariant. -/
theorem psl_haar_isMulRightInvariant (μ : Measure PSL2) [Measure.IsHaarMeasure μ] :
    Measure.IsMulRightInvariant μ := by
  constructor
  intro g
  rw [Measure.map_right_mul_eq_modularCharacterFun_smul,
    psl_modularCharacter_eq_one, one_smul]

end WP.V5.Local.FrameRight
