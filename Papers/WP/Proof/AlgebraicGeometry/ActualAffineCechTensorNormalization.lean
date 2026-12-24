import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.RingTheory.Flat.Stability

/-! Coordinate normalizations for the actual tensor algebra of the affine
Čech overlap. The chosen legs are the two literal tensor inclusions. -/

noncomputable section
set_option autoImplicit false

open scoped TensorProduct

namespace WP.AlgebraicGeometry.AffineDescent.AffineCech

variable {R S A : Type} [CommRing R] [CommRing S] [CommRing A]
  [Algebra R S] [Algebra R A] [Algebra S A] [IsScalarTower R S A]

/-- The overlap with scalar action through the first actual tensor factor
has coordinates `S ⊗[R] A` with the second scalar displayed first. -/
def normalizeLeftOverlap : ((S ⊗[R] S) ⊗[S] A) ≃ₐ[R] S ⊗[R] A :=
  (Algebra.TensorProduct.comm S (S ⊗[R] S) A).restrictScalars R |>.trans
    ((Algebra.TensorProduct.cancelBaseChange R S S A S).restrictScalars R |>.trans
      (Algebra.TensorProduct.comm R A S))

local notation "E" => normalizeLeftOverlap (R := R) (S := S) (A := A)

/-- The first original coefficient acts on the original section, and the
second original coefficient stays in its own tensor factor. -/
theorem normalizeLeftOverlap_tmul (s t : S) (a : A) :
    E ((s ⊗ₜ[R] t) ⊗ₜ[S] a) = t ⊗ₜ[R] (s • a) := by
  unfold normalizeLeftOverlap
  rw [AlgEquiv.trans_apply, AlgEquiv.restrictScalars_apply, Algebra.TensorProduct.comm_tmul,
    AlgEquiv.trans_apply, AlgEquiv.restrictScalars_apply,
    Algebra.TensorProduct.cancelBaseChange_tmul, Algebra.TensorProduct.comm_tmul]

/-- The inverse places the surviving scalar back on the second original leg. -/
theorem normalizeLeftOverlap_symm_tmul (s : S) (a : A) :
    (E).symm (s ⊗ₜ[R] a) = ((1 : S) ⊗ₜ[R] s) ⊗ₜ[S] a := by
  apply (E).injective
  rw [AlgEquiv.apply_symm_apply, normalizeLeftOverlap_tmul, one_smul]

/-- In normalized coordinates the literal scalar action of the double base
acts through both original inclusions. -/
theorem normalizeLeftOverlap_algebraMap_tmul (s t : S) :
    E (algebraMap (S ⊗[R] S) ((S ⊗[R] S) ⊗[S] A) (s ⊗ₜ[R] t)) =
      t ⊗ₜ[R] algebraMap S A s := by
  change E ((s ⊗ₜ[R] t) ⊗ₜ[S] (1 : A)) = _
  rw [normalizeLeftOverlap_tmul, Algebra.smul_def, mul_one]

/-- The overlap normalization preserves every actual extended homogeneous
submodule. The comparison works for any original ground-linear submodule. -/
theorem normalizeLeftOverlap_mem_baseChange (L : Submodule S A) (x : (S ⊗[R] S) ⊗[S] A) :
    E x ∈ (L.restrictScalars R).baseChange S ↔ x ∈ L.baseChange (S ⊗[R] S) := by
  let K := S ⊗[R] S
  let L₀ := L.restrictScalars R
  let f := L.subtype.baseChange K
  let g := L₀.subtype.baseChange S
  have forward (z : K ⊗[S] L) : E (f z) ∈ L₀.baseChange S := by
    induction z using TensorProduct.inductionOn with
    | add v w hv hw => simpa only [map_add] using Submodule.add_mem _ hv hw
    | tmul k a =>
      change E (k ⊗ₜ[S] a.val) ∈ L₀.baseChange S
      induction k using TensorProduct.inductionOn with
      | add v w hv hw =>
        simpa only [TensorProduct.add_tmul, map_add] using Submodule.add_mem _ hv hw
      | tmul s t =>
        rw [normalizeLeftOverlap_tmul]
        exact Submodule.tmul_mem_baseChange_of_mem _ (L.smul_mem s a.2)
  have backward (z : S ⊗[R] L₀) : (E).symm (g z) ∈ L.baseChange K := by
    induction z using TensorProduct.inductionOn with
    | add v w hv hw => simpa only [map_add] using Submodule.add_mem _ hv hw
    | tmul s a =>
      change (E).symm (s ⊗ₜ[R] a.val) ∈ L.baseChange K
      rw [normalizeLeftOverlap_symm_tmul]
      exact Submodule.tmul_mem_baseChange_of_mem _ a.2
  constructor
  · rintro ⟨y,hy⟩
    simpa only [show g y = E x from hy, AlgEquiv.symm_apply_apply] using backward y
  · rintro ⟨y,rfl⟩
    exact forward y

/-- The double base with its scalar action through the second actual tensor
factor. The carrier is the same double tensor ring. -/
def RightOverlapScalarRing (R S : Type) [CommRing R] [CommRing S] [Algebra R S] : Type :=
  S ⊗[R] S

local notation "K₂" => RightOverlapScalarRing R S

instance : CommRing K₂ := inferInstanceAs (CommRing (S ⊗[R] S))

instance : Algebra S K₂ := Algebra.TensorProduct.rightAlgebra (R := R) (A := S) (B := S)

instance : Algebra R K₂ := inferInstanceAs (Algebra R (S ⊗[R] S))

instance : IsScalarTower R S K₂ :=
  Algebra.TensorProduct.right_isScalarTower (R := R) (A := S) (B := S)

private def swapRightPair : K₂ ≃ₐ[S] S ⊗[R] S where
  __ := (Algebra.TensorProduct.comm R S S).toRingEquiv
  commutes' s := Algebra.TensorProduct.comm_tmul (R := R) (1 : S) s

/-- The actual right-overlap normalization exchanges the two base legs
before applying the original left normalization. -/
def normalizeRightOverlap : (K₂ ⊗[S] A) ≃ₐ[R] S ⊗[R] A :=
  ((Algebra.TensorProduct.congr (swapRightPair (R := R) (S := S))
    (AlgEquiv.refl : A ≃ₐ[S] A)).restrictScalars R).trans E

local notation "E₂" => normalizeRightOverlap (R := R) (S := S) (A := A)

/-- For the right overlap the first scalar remains the front coordinate. -/
theorem normalizeRightOverlap_tmul (s t : S) (a : A) :
    E₂ ((show K₂ from s ⊗ₜ[R] t) ⊗ₜ[S] a) = s ⊗ₜ[R] (t • a) := by
  unfold normalizeRightOverlap
  rw [AlgEquiv.trans_apply, AlgEquiv.restrictScalars_apply, Algebra.TensorProduct.congr_apply,
    Algebra.TensorProduct.map_tmul,
    AlgEquiv.coe_toAlgHom]
  change E ((t ⊗ₜ[R] s) ⊗ₜ[S] a) = _
  exact normalizeLeftOverlap_tmul t s a

/-- The right scalar readout is the corresponding exchange of the two literal factors. -/
theorem normalizeRightOverlap_algebraMap_tmul (s t : S) :
    E₂ (algebraMap K₂ (K₂ ⊗[S] A) (show K₂ from s ⊗ₜ[R] t)) =
      s ⊗ₜ[R] algebraMap S A t := by
  change E₂ ((show K₂ from s ⊗ₜ[R] t) ⊗ₜ[S] (1 : A)) = _
  rw [normalizeRightOverlap_tmul, Algebra.smul_def, mul_one]

instance [Module.Flat R S] : Module.Flat S K₂ :=
  Module.Flat.of_linearEquiv (swapRightPair (R := R) (S := S)).toLinearEquiv

omit [Algebra R A] [IsScalarTower R S A] in
private theorem swapRightPair_baseChange_mem (L : Submodule S A) (x : K₂ ⊗[S] A) :
    Algebra.TensorProduct.congr (swapRightPair (R := R) (S := S))
        (AlgEquiv.refl : A ≃ₐ[S] A) x ∈ L.baseChange (S ⊗[R] S) ↔ x ∈ L.baseChange K₂ := by
  let e := Algebra.TensorProduct.congr (swapRightPair (R := R) (S := S))
    (AlgEquiv.refl : A ≃ₐ[S] A)
  let j := TensorProduct.congr (swapRightPair (R := R) (S := S)).toLinearEquiv
    (LinearEquiv.refl S L)
  let f := L.subtype.baseChange K₂
  let g := L.subtype.baseChange (S ⊗[R] S)
  have hc (y : K₂ ⊗[S] L) : e (f y) = g (j y) := by
    induction y using TensorProduct.inductionOn with
    | tmul k a => rfl
    | add v w hv hw => simp only [map_add, hv, hw]
  constructor
  · rintro ⟨y,hy⟩
    obtain ⟨z,rfl⟩ := j.surjective y
    exact ⟨z, e.injective ((hc z).trans hy)⟩
  · rintro ⟨y,rfl⟩
    exact ⟨j y, (hc y).symm⟩

/-- The literal right-scalar overlap normalization preserves the same
original homogeneous submodule in normalized coordinates. -/
theorem normalizeRightOverlap_mem_baseChange (L : Submodule S A) (x : K₂ ⊗[S] A) :
    E₂ x ∈ (L.restrictScalars R).baseChange S ↔ x ∈ L.baseChange K₂ := by
  unfold normalizeRightOverlap
  rw [AlgEquiv.trans_apply, AlgEquiv.restrictScalars_apply, normalizeLeftOverlap_mem_baseChange,
    swapRightPair_baseChange_mem]

end WP.AlgebraicGeometry.AffineDescent.AffineCech
