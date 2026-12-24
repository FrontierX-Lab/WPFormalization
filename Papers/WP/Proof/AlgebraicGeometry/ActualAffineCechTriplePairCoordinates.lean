import Papers.WP.Proof.AlgebraicGeometry.ActualAffineCechTripleNormalization

/-! Exact coordinate readout of the actual pair restrictions in the
three normalized affine triple charts. -/

noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory
open scoped TensorProduct

namespace WP.AlgebraicGeometry.AffineDescent.AffineCech

variable {R S A : Type} [CommRing R] [CommRing S] [CommRing A]
  [Algebra R S] [Algebra R A] [Algebra S A] [IsScalarTower R S A]

local notation "K" => S ⊗[R] S
local notation "K₂" => RightOverlapScalarRing R S
local notation "T₁" => S ⊗[R] (S ⊗[R] S)
local notation "T₂" => MiddleTripleScalarRing R S
local notation "T₃" => LastTripleScalarRing R S

private def pair₁₂_first : K →ₐ[S] T₁ where
  __ := (affineLineCech₁₂ (R := R) (B := S)).toRingHom
  commutes' s := by
    change affineLineCech₁₂ (s ⊗ₜ[R] (1 : S)) = s ⊗ₜ[R] (1 : S ⊗[R] S)
    simp only [affineLineCech₁₂, Algebra.TensorProduct.map_tmul, AlgHom.id_apply, map_one]

private def pair₁₂_middle : K₂ →ₐ[S] T₂ where
  __ := (affineLineCech₁₂ (R := R) (B := S)).toRingHom
  commutes' s := by
    change affineLineCech₁₂ ((1 : S) ⊗ₜ[R] s) = (show T₁ from algebraMap S T₂ s)
    rw [middleTriple_algebraMap]
    simp only [affineLineCech₁₂, Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
      Algebra.TensorProduct.includeLeft_apply]

private def pair₂₃_middle : K →ₐ[S] T₂ where
  __ := (affineLineCech₂₃ (R := R) (B := S)).toRingHom
  commutes' s := by
    change (1 : S) ⊗ₜ[R] (s ⊗ₜ[R] (1 : S)) = (show T₁ from algebraMap S T₂ s)
    exact (middleTriple_algebraMap R S s).symm

private def pair₂₃_last : K₂ →ₐ[S] T₃ where
  __ := (affineLineCech₂₃ (R := R) (B := S)).toRingHom
  commutes' s := by
    change (1 : S) ⊗ₜ[R] ((1 : S) ⊗ₜ[R] s) = (show T₁ from algebraMap S T₃ s)
    exact (lastTriple_algebraMap R S s).symm

private def pair₁₃_first : K →ₐ[S] T₁ where
  __ := (affineLineCech₁₃ (R := R) (B := S)).toRingHom
  commutes' s := by
    change affineLineCech₁₃ (s ⊗ₜ[R] (1 : S)) = s ⊗ₜ[R] (1 : S ⊗[R] S)
    simp only [affineLineCech₁₃, Algebra.TensorProduct.map_tmul, AlgHom.id_apply, map_one]

private def pair₁₃_last : K₂ →ₐ[S] T₃ where
  __ := (affineLineCech₁₃ (R := R) (B := S)).toRingHom
  commutes' s := by
    change affineLineCech₁₃ ((1 : S) ⊗ₜ[R] s) = (show T₁ from algebraMap S T₃ s)
    rw [lastTriple_algebraMap]
    simp only [affineLineCech₁₃, Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
      Algebra.TensorProduct.includeRight_apply]

/-- Original restriction from the first pair to the first triple scalar action. -/
abbrev affineTriplePair₁₂_firstGround : K →ₐ[S] T₁ := pair₁₂_first

/-- Original restriction from the first pair to the middle triple scalar action. -/
abbrev affineTriplePair₁₂_middleGround : K₂ →ₐ[S] T₂ := pair₁₂_middle

/-- Original restriction from the last pair to the middle triple scalar action. -/
abbrev affineTriplePair₂₃_middleGround : K →ₐ[S] T₂ := pair₂₃_middle

/-- Original restriction from the last pair to the last triple scalar action. -/
abbrev affineTriplePair₂₃_lastGround : K₂ →ₐ[S] T₃ := pair₂₃_last

/-- Original restriction from the outer pair to the first triple scalar action. -/
abbrev affineTriplePair₁₃_firstGround : K →ₐ[S] T₁ := pair₁₃_first

/-- Original restriction from the outer pair to the last triple scalar action. -/
abbrev affineTriplePair₁₃_lastGround : K₂ →ₐ[S] T₃ := pair₁₃_last

/-- The affine spectrum of an original scalar comparison agrees with
the composite of its actual original ground maps. -/
theorem affineCech_specMap_ground_comp {D T : Type} [CommRing D] [CommRing T]
    [Algebra S D] [Algebra S T] (k : D →ₐ[S] T) :
    Spec.map (CommRingCat.ofHom k.toRingHom) ≫
        Spec.map (CommRingCat.ofHom (algebraMap S D)) =
      Spec.map (CommRingCat.ofHom (algebraMap S T)) := by
  rw [← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  exact RingHom.ext k.commutes

/-- The original pair restriction is the actual spectrum map of these scalar coordinates. -/
theorem affineTriplePair₁₂_firstGround_specMap :
    Spec.map (CommRingCat.ofHom (affineTriplePair₁₂_firstGround (R := R) (S := S)).toRingHom) =
      affineTriplePair₁₂ R S := rfl

/-- The original pair restriction is the actual spectrum map of these scalar coordinates. -/
theorem affineTriplePair₁₂_middleGround_specMap :
    Spec.map (CommRingCat.ofHom (affineTriplePair₁₂_middleGround (R := R) (S := S)).toRingHom) =
      affineTriplePair₁₂ R S := rfl

/-- The original pair restriction is the actual spectrum map of these scalar coordinates. -/
theorem affineTriplePair₂₃_middleGround_specMap :
    Spec.map (CommRingCat.ofHom (affineTriplePair₂₃_middleGround (R := R) (S := S)).toRingHom) =
      affineTriplePair₂₃ R S := rfl

/-- The original pair restriction is the actual spectrum map of these scalar coordinates. -/
theorem affineTriplePair₂₃_lastGround_specMap :
    Spec.map (CommRingCat.ofHom (affineTriplePair₂₃_lastGround (R := R) (S := S)).toRingHom) =
      affineTriplePair₂₃ R S := rfl

/-- The original pair restriction is the actual spectrum map of these scalar coordinates. -/
theorem affineTriplePair₁₃_firstGround_specMap :
    Spec.map (CommRingCat.ofHom (affineTriplePair₁₃_firstGround (R := R) (S := S)).toRingHom) =
      affineTriplePair₁₃ R S := rfl

/-- The original pair restriction is the actual spectrum map of these scalar coordinates. -/
theorem affineTriplePair₁₃_lastGround_specMap :
    Spec.map (CommRingCat.ofHom (affineTriplePair₁₃_lastGround (R := R) (S := S)).toRingHom) =
      affineTriplePair₁₃ R S := rfl

/-- Actual scalar extension from the first pair to the first triple coefficient chart. -/
def triplePair₁₂_firstCoefficients : K ⊗[S] A →ₐ[S] T₁ ⊗[S] A :=
  Algebra.TensorProduct.map pair₁₂_first (AlgHom.id S A)

/-- Actual scalar extension from the first pair to the middle triple coefficient chart. -/
def triplePair₁₂_middleCoefficients : K₂ ⊗[S] A →ₐ[S] T₂ ⊗[S] A :=
  Algebra.TensorProduct.map pair₁₂_middle (AlgHom.id S A)

/-- Actual scalar extension from the last pair to the middle triple coefficient chart. -/
def triplePair₂₃_middleCoefficients : K ⊗[S] A →ₐ[S] T₂ ⊗[S] A :=
  Algebra.TensorProduct.map pair₂₃_middle (AlgHom.id S A)

/-- Actual scalar extension from the last pair to the last triple coefficient chart. -/
def triplePair₂₃_lastCoefficients : K₂ ⊗[S] A →ₐ[S] T₃ ⊗[S] A :=
  Algebra.TensorProduct.map pair₂₃_last (AlgHom.id S A)

/-- Actual scalar extension from the outer pair to the first triple coefficient chart. -/
def triplePair₁₃_firstCoefficients : K ⊗[S] A →ₐ[S] T₁ ⊗[S] A :=
  Algebra.TensorProduct.map pair₁₃_first (AlgHom.id S A)

/-- Actual scalar extension from the outer pair to the last triple coefficient chart. -/
def triplePair₁₃_lastCoefficients : K₂ ⊗[S] A →ₐ[S] T₃ ⊗[S] A :=
  Algebra.TensorProduct.map pair₁₃_last (AlgHom.id S A)

/-- The first pair reads the two normalized coordinates with the last
original scalar set to the unit. -/
theorem triplePair₁₂_normalized_tmul (s t : S) (x : A) :
    normalizeTripleFirst (R := R) (S := S) (A := A)
      (triplePair₁₂_firstCoefficients (R := R) (S := S) (A := A)
          ((s ⊗ₜ[R] t) ⊗ₜ[S] x)) =
      t ⊗ₜ[R] ((1 : S) ⊗ₜ[R] (s • x)) ∧
    normalizeTripleMiddle (R := R) (S := S) (A := A)
        (triplePair₁₂_middleCoefficients (R := R) (S := S) (A := A)
          ((show K₂ from s ⊗ₜ[R] t) ⊗ₜ[S] x)) =
      s ⊗ₜ[R] ((1 : S) ⊗ₜ[R] (t • x)) := by
  constructor
  · change normalizeTripleFirst (R := R) (S := S) (A := A)
      ((affineLineCech₁₂ (s ⊗ₜ[R] t)) ⊗ₜ[S] x) = _
    simp only [affineLineCech₁₂, Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
      Algebra.TensorProduct.includeLeft_apply, normalizeTripleFirst_tmul]
  · change normalizeTripleMiddle (R := R) (S := S) (A := A)
      ((show T₂ from affineLineCech₁₂ (s ⊗ₜ[R] t)) ⊗ₜ[S] x) = _
    simp only [affineLineCech₁₂, Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
      Algebra.TensorProduct.includeLeft_apply, normalizeTripleMiddle_tmul]

/-- The last pair reads the two normalized coordinates with the first
original scalar set to the unit. -/
theorem triplePair₂₃_normalized_tmul (s t : S) (x : A) :
    normalizeTripleMiddle (R := R) (S := S) (A := A)
      (triplePair₂₃_middleCoefficients (R := R) (S := S) (A := A)
          ((s ⊗ₜ[R] t) ⊗ₜ[S] x)) =
      (1 : S) ⊗ₜ[R] (t ⊗ₜ[R] (s • x)) ∧
    normalizeTripleLast (R := R) (S := S) (A := A)
        (triplePair₂₃_lastCoefficients (R := R) (S := S) (A := A)
          ((show K₂ from s ⊗ₜ[R] t) ⊗ₜ[S] x)) =
      (1 : S) ⊗ₜ[R] (s ⊗ₜ[R] (t • x)) := by
  constructor
  · change normalizeTripleMiddle (R := R) (S := S) (A := A)
      ((show T₂ from (1 : S) ⊗ₜ[R] (s ⊗ₜ[R] t)) ⊗ₜ[S] x) = _
    exact normalizeTripleMiddle_tmul (R := R) 1 s t x
  · change normalizeTripleLast (R := R) (S := S) (A := A)
      ((show T₃ from (1 : S) ⊗ₜ[R] (s ⊗ₜ[R] t)) ⊗ₜ[S] x) = _
    exact normalizeTripleLast_tmul (R := R) 1 s t x

/-- The outer pair reads the two normalized coordinates with the middle
original scalar set to the unit. -/
theorem triplePair₁₃_normalized_tmul (s t : S) (x : A) :
    normalizeTripleFirst (R := R) (S := S) (A := A)
      (triplePair₁₃_firstCoefficients (R := R) (S := S) (A := A)
          ((s ⊗ₜ[R] t) ⊗ₜ[S] x)) =
      (1 : S) ⊗ₜ[R] (t ⊗ₜ[R] (s • x)) ∧
    normalizeTripleLast (R := R) (S := S) (A := A)
        (triplePair₁₃_lastCoefficients (R := R) (S := S) (A := A)
          ((show K₂ from s ⊗ₜ[R] t) ⊗ₜ[S] x)) =
      s ⊗ₜ[R] ((1 : S) ⊗ₜ[R] (t • x)) := by
  constructor
  · change normalizeTripleFirst (R := R) (S := S) (A := A)
      ((affineLineCech₁₃ (s ⊗ₜ[R] t)) ⊗ₜ[S] x) = _
    simp only [affineLineCech₁₃, Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
      Algebra.TensorProduct.includeRight_apply, normalizeTripleFirst_tmul]
  · change normalizeTripleLast (R := R) (S := S) (A := A)
      ((show T₃ from affineLineCech₁₃ (s ⊗ₜ[R] t)) ⊗ₜ[S] x) = _
    simp only [affineLineCech₁₃, Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
      Algebra.TensorProduct.includeRight_apply, normalizeTripleLast_tmul]

end WP.AlgebraicGeometry.AffineDescent.AffineCech
