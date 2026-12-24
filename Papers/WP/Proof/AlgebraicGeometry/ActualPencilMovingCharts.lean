import Papers.WP.Proof.AlgebraicGeometry.ActualPencilAdmissible

/-! The reciprocal and vector equations on the actual two open preimages. -/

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

variable [X.IsSeparated]

theorem reciprocal_iff (a : Γ(X, U)) (b : Γ(X, V)) :
    left (j ⁻¹ᵁ U) (j ⁻¹ᵁ V) (jet H C.affineU C.g a) *
      right (j ⁻¹ᵁ U) (j ⁻¹ᵁ V) (jet H C.affineV C.f b) = 1 ↔
      L a = L C.g ^ 2 * -(M b) := by
  have hu := jet_res H C.affineU (C.affineU.inf C.affineV) inf_le_left C.g a
  have hv := jet_res H C.affineV (C.affineU.inf C.affineV) inf_le_right C.f b
  change left (j ⁻¹ᵁ U) (j ⁻¹ᵁ V) _ = _ at hu
  change right (j ⁻¹ᵁ U) (j ⁻¹ᵁ V) _ = _ at hv
  rw [hu, hv]
  exact jet_inverse _ _ C.reciprocal _ _

theorem matches_iff (a : Γ(X, U)) (i : I) (u : Γ(X, U)) (v : Γ(X, V)) :
    Matches (jet H C.affineU C.g a) (degree m h i)
      (jet H C.affineU (B.x (some i)) u) (jet H C.affineV (B.y (some i)) v) ↔
      L u - L C.g ^ degree m h i * M v = forcing B i * L a := by
  have ha := C.affineU.inf C.affineV
  have hg := jet_res H C.affineU ha inf_le_left C.g a
  have hu := jet_res H C.affineU ha inf_le_left (B.x (some i)) u
  have hv := jet_res H C.affineV ha inf_le_right (B.y (some i)) v
  change left (j ⁻¹ᵁ U) (j ⁻¹ᵁ V) _ = _ at hg hu
  change right (j ⁻¹ᵁ U) (j ⁻¹ᵁ V) _ = _ at hv
  rw [Matches, hu, hg, hv]
  exact jet_match _ _ (degree m h i) _ _ _ _ _ _ (B.match_on (some i))

end WP.AlgebraicGeometry.MarkedCurves.PencilLift.Variation
