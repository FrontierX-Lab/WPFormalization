import Papers.WP.Proof.AlgebraicGeometry.ActualPencilMovingCharts

/-! Integration of every admissible velocity to a frame on the trivial first-order family. -/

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

abbrev Motion (C : Coordinates X) (m h : ℕ) := Data Γ(X, C.U) Γ(X, C.V) m h

variable [X.IsSeparated] {z : Motion C m h} (hz : Admissible B z)

def moving (hz : Admissible B z) : Coordinates Y := by
  let _ := affine_pullback H
  refine ⟨j ⁻¹ᵁ U, j ⁻¹ᵁ V, jet H C.affineU C.g z.1.1, jet H C.affineV C.f z.1.2,
    C.affineU.preimage j, C.affineV.preimage j, ?_, ?_, ?_, ?_⟩
  · rw [← j.preimage_sup, C.cover, j.preimage_top]
  · rw [jet_basic, C.basicU, j.preimage_inf]
  · rw [jet_basic, C.basicV, j.preimage_inf]
  · exact (reciprocal_iff (C := C) H z.1.1 z.1.2).mpr hz.1

def dx (z : Data Γ(X, U) Γ(X, V) m h) : Primitive m h → Γ(X, U)
  | none => 0
  | some i => (z.2 i).1

def dy (z : Data Γ(X, U) Γ(X, V) m h) : Primitive m h → Γ(X, V)
  | none => 0
  | some i => (z.2 i).2

omit [X.IsSeparated] in
theorem jet_one {O : X.Opens} (hu : IsAffineOpen O) : jet H hu 1 0 = 1 :=
  (expand H hu).map_one

def movingFrame : AffineFrame p (moving H B hz) (weight m h) none := by
  have hx : jet H C.affineU (B.x none) (dx z none) = 1 := by
    rw [B.unitU, dx, jet_one]
  have hy : jet H C.affineV (B.y none) (dy z none) = 1 := by
    rw [B.unitV, dy, jet_one]
  refine ⟨fun i => jet H C.affineU (B.x i) (dx z i),
    fun i => jet H C.affineV (B.y i) (dy z i), hx, hy, ?_, ?_, ?_⟩
  · rintro (_ | i)
    · change Matches (jet H C.affineU C.g z.1.1) 0 (jet H _ _ _) (jet H _ _ _)
      rw [hx, hy, Matches, map_one, map_one, pow_zero, one_mul]
    · exact (matches_iff H B z.1.1 i (z.2 i).1 (z.2 i).2).mpr (hz.2 i)
  · exact expand_basis H C.affineU (coeff C.g z.1.1)
      (fun i => coeff (B.x i) (dx z i)) B.basisU
  · exact expand_basis H C.affineV (coeff C.f z.1.2)
      (fun i => coeff (B.y i) (dy z i)) B.basisV

end WP.AlgebraicGeometry.MarkedCurves.PencilLift.Variation
