import Papers.WP.Proof.Local.CoreEndsDictionary.Parabolic

noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.Local.CoreEndsDictionary
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.FN
open WP.Geometry.HyperbolicCusps
variable (Gamma : SurfaceGroup) (l : SL2Lift (Deck Gamma))

lemma primitive_lift_iff (a : l.group) : IsPrimitiveDeck Gamma (l.equivalence a) ↔
    a ≠ 1 ∧ ∀ b : l.group, ∀ m : ℕ, 2 ≤ m → b^m ≠ a := by
  constructor
  · rintro ⟨hne,hp⟩
    refine ⟨?_,?_⟩
    · intro he
      apply hne
      rw [he,map_one]
    · intro b m hm he
      apply hp (l.equivalence b) m hm
      simpa only [map_pow] using congrArg l.equivalence he
  · rintro ⟨hne,hp⟩
    refine ⟨?_,?_⟩
    · intro he
      apply hne
      apply l.equivalence.injective
      simpa only [map_one] using he
    · intro b m hm he
      apply hp (l.equivalence.symm b) m hm
      apply l.equivalence.injective
      simpa only [map_pow,MulEquiv.apply_symm_apply] using he

def peripheralLift {n : ℕ} (Q : PeripheralSystem Gamma n) (i : Fin n) : l.group :=
  l.equivalence.symm (Q.generator i)

lemma peripheralLift_primitive {n : ℕ} (Q : PeripheralSystem Gamma n) (i : Fin n) :
    peripheralLift Gamma l Q i ≠ 1 ∧ ∀ b : l.group, ∀ m : ℕ, 2 ≤ m → b^m ≠ peripheralLift Gamma l Q i := by
  apply (primitive_lift_iff Gamma l _).mp
  simpa only [peripheralLift,MulEquiv.apply_symm_apply] using Q.primitive i

lemma peripheralLift_trace {n : ℕ} (Q : PeripheralSystem Gamma n) (i : Fin n) :
    |Matrix.trace (peripheralLift Gamma l Q i : SL(2,ℝ)).val|=2 := by
  apply (lift_parabolic_iff Gamma l _ (peripheralLift_primitive Gamma l Q i).1).mp
  simpa only [peripheralLift,MulEquiv.apply_symm_apply] using Q.parabolic i

/-- An actual signed SL primitive parabolic, not merely a numeric cusp tag. -/
def peripheralPrimitive {n : ℕ} (Q : PeripheralSystem Gamma n) (i : Fin n) : primitiveParabolics l.group :=
  ⟨peripheralLift Gamma l Q i,(peripheralLift_primitive Gamma l Q i).1,
    peripheralLift_trace Gamma l Q i,(peripheralLift_primitive Gamma l Q i).2⟩

def peripheralCuspClass {n : ℕ} (Q : PeripheralSystem Gamma n) (i : Fin n) : ParabolicCuspClass l.group :=
  Quotient.mk (parabolicCuspSetoid l.group) (peripheralPrimitive Gamma l Q i)

end WP.V5.Local.CoreEndsDictionary
