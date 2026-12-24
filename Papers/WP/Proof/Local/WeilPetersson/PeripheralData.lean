import Papers.WP.Proof.Local.Joint.CanonicalDeck
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.FinTwo

/-! Actual PSL parabolics and labeled peripheral conjugacy classes. No
integer called a cusp count substitutes for these conditions. Existence of
such a system and its geometric cusp-end correspondence are not supplied. -/

noncomputable section
set_option autoImplicit false
open scoped UpperHalfPlane MatrixGroups
open Set
namespace WP.V5.Local.FN
open WP.V5.Local WP.V5.Local.Representation

/-- A genuine parabolic matrix lift: non-scalar with zero discriminant in
Mathlib. This excludes central matrices, rather than testing only trace²=4. -/
def IsParabolicPSL (a : PSL2) : Prop :=
  ∃ A : SL(2, ℝ), (QuotientGroup.mk A : PSL2) = a ∧ A.val.IsParabolic

theorem isParabolicPSL_mk (A : SL(2, ℝ)) (hA : A.val.IsParabolic) :
    IsParabolicPSL (QuotientGroup.mk A) := ⟨A, rfl, hA⟩

def IsPrimitiveDeck (Γ : SurfaceGroup) (a : Deck Γ) : Prop :=
  a ≠ 1 ∧ ∀ b : Deck Γ, ∀ m : ℕ, 2 ≤ m → b ^ m ≠ a

/-- Labels enumerate all maximal parabolic conjugacy classes: each generator
is actually parabolic and primitive, distinct labels are not conjugate even
after reversing the generator, and every parabolic is a conjugate of a nonzero
integer power of a labeled generator. The reference may be closed (n=0). -/
structure PeripheralSystem (Γ : SurfaceGroup) (n : ℕ) where
  generator : Fin n → Deck Γ
  parabolic : ∀ j, IsParabolicPSL (generator j : PSL2)
  primitive : ∀ j, IsPrimitiveDeck Γ (generator j)
  distinct : ∀ i j, i ≠ j → ¬∃ b : Deck Γ,
    generator j = b * generator i * b⁻¹ ∨ generator j = b * (generator i)⁻¹ * b⁻¹
  complete : ∀ a : Deck Γ, IsParabolicPSL (a : PSL2) ↔
    ∃ (j : Fin n) (b : Deck Γ) (k : ℤ), k ≠ 0 ∧ a = b * (generator j) ^ k * b⁻¹

/-- A marking change fixes each cusp label and the oriented peripheral loop
class. Merely permuting the labels or inverting a generator is not accepted. -/
def PreservesPeripheralLabels {Γ : SurfaceGroup} {n : ℕ}
    (P : PeripheralSystem Γ n) (a : MulAut (Deck Γ)) : Prop :=
  ∀ j, ∃ b : Deck Γ, a (P.generator j) = b * P.generator j * b⁻¹

end WP.V5.Local.FN
