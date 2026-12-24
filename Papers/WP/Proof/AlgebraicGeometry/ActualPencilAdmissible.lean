import Papers.WP.Proof.AlgebraicGeometry.ActualPencilVariationRank
import Papers.WP.Proof.AlgebraicGeometry.ActualPencilDualIdentities

/-! The vector space of admissible velocities of a fixed framed pencil. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Module
open WP.AlgebraicGeometry.CurveGenus WP.AlgebraicGeometry.MarkedCurves.PencilGrad
open scoped TensorProduct

namespace WP.AlgebraicGeometry.MarkedCurves.PencilLift.Variation

open TrivSqZeroExt
open scoped DualNumber
variable {K : Type} [Field K] {X Y : Scheme.{0}}
    {q : X ⟶ Spec (CommRingCat.of K)} {p : Y ⟶ Spec (CommRingCat.of K[ε])}
    {j : Y ⟶ X} (H : IsPullback j p q (Spec.map (CommRingCat.ofHom (algebraMap K K[ε]))))

variable {m h : ℕ} {C : Coordinates X} (B : AffineFrame q C (weight m h) none)

local notation "U" => C.U
local notation "V" => C.V
local notation "W" => C.U ⊓ C.V
local notation "L" => left U V
local notation "M" => right U V
local notation "I" => Fin m ⊕ Fin h

def forcing (i : I) : Γ(X, W) :=
  (degree m h i : Γ(X, W)) * (L C.g) ^ (degree m h i).pred * M (B.y (some i))

def Admissible (z : Data Γ(X, U) Γ(X, V) m h) : Prop :=
  L z.1.1 = L C.g ^ 2 * -(M z.1.2) ∧ ∀ i,
    L (z.2 i).1 - L C.g ^ degree m h i * M (z.2 i).2 = forcing B i * L z.1.1

def space :
    letI : Algebra K Γ(X, U) := (affineGroundConstants q U).hom.toAlgebra
    letI : Algebra K Γ(X, V) := (affineGroundConstants q V).hom.toAlgebra
    Submodule K (Data Γ(X, U) Γ(X, V) m h) := by
  let _ : Algebra K Γ(X, U) := (affineGroundConstants q U).hom.toAlgebra
  let _ : Algebra K Γ(X, V) := (affineGroundConstants q V).hom.toAlgebra
  let _ : Algebra K Γ(X, W) := (affineGroundConstants q W).hom.toAlgebra
  exact velocities (affineGroundRestriction q (inf_le_left : W ≤ U))
    (affineGroundRestriction q (inf_le_right : W ≤ V)) C.g (degree m h) (forcing B)

theorem mem_space (z : Data Γ(X, U) Γ(X, V) m h) : z ∈ space B ↔ Admissible B z := by
  change (L z.1.1 = L C.g ^ 2 * M (-z.1.2) ∧ ∀ i,
    L (z.2 i).1 - L C.g ^ degree m h i * M (z.2 i).2 = forcing B i * L z.1.1) ↔ _
  rw [map_neg]
  rfl

theorem space_rank :
    letI : Algebra K Γ(X, U) := (affineGroundConstants q U).hom.toAlgebra
    letI : Algebra K Γ(X, V) := (affineGroundConstants q V).hom.toAlgebra
    Module.Finite K (space B) ∧ finrank K (space B) = count m h :=
  frame_rank B (forcing B)

end WP.AlgebraicGeometry.MarkedCurves.PencilLift.Variation
