import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneVolumeSpecialization

/-! Both determinants representing the corrected coefficient specialize over
every homomorphism carrying the six section frames to the designated frames. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.AlgebraicGeometry.MarkedCurves.ArbitraryLogarithmic

namespace WP.AlgebraicGeometry.MarkedCurves.Deligne.Symbol

variable {R : Type} [CommRing R] {a b d g k m n r s t l : ℕ}
    {F : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g n}

variable {T : Type} [CommRing T] {u : ℕ}
    {G : StableMarkedCurveFamily (Spec (CommRingCat.of T)) g n}
    (φ : R →+* T) (σ : ringOf F →+* ringOf G)
    (hσ : ∀ c, σ (algebraMap R (ringOf F) c) = algebraMap T (ringOf G) (φ c))
    {f : SectionBasis F 5 s} {j : SectionBasis F 6 t} {a₈ : SectionBasis F 8 u}
    {f' : SectionBasis G 5 s} {j' : SectionBasis G 6 t} {b₈ : SectionBasis G 8 u}
    {d₂ d₃ d₄ : ℕ}
    {x₂ : SectionBasis F 2 d₂} {x₃ : SectionBasis F 3 d₃} {x₄ : SectionBasis F 4 d₄}
    {y₂ : SectionBasis G 2 d₂} {y₃ : SectionBasis G 3 d₃} {y₄ : SectionBasis G 4 d₄}
    (hf : ∀ i, σ (f.val i) = f'.val i) (hj : ∀ i, σ (j.val i) = j'.val i)
    (ha : ∀ i, σ (a₈.val i) = b₈.val i)
    {v v' : Fin k → ringOf F} {w w' : Fin m → ringOf F}
    (hv : ∀ i, v i ∈ actualStablePowerPiece F 5)
    (hv' : ∀ i, v' i ∈ actualStablePowerPiece F 6)
    (hw : ∀ i, w i ∈ actualStablePowerPiece F 5)
    (hw' : ∀ i, w' i ∈ actualStablePowerPiece F 6)
    {c q h i : ringOf F}
    (hc : c ∈ actualStablePowerPiece F 3) (hq : q ∈ actualStablePowerPiece F 2)
    (hh : h ∈ actualStablePowerPiece F 3) (hi : i ∈ actualStablePowerPiece F 2)

theorem grade_mul {c : ringOf F} (hc : c ∈ actualStablePowerPiece F a)
    {v : Fin k → ringOf F} (hv : ∀ i, v i ∈ actualStablePowerPiece F b)
    (i : Fin k) : c * v i ∈ actualStablePowerPiece F (a + b) :=
  SetLike.mul_mem_graded (A := actualStablePowerPiece F) hc (hv i)

include hσ hf hj ha hv hv' hw hw' hc hq hh hi

theorem above_specialize
    (h₃ : ∀ i, σ (x₃.val i) = y₃.val i) :
    φ (above f j a₈ v v' w w' ⟨_,_,_,x₂,x₃,x₄⟩ c q h i) =
      above f' j' b₈ (σ ∘ v) (σ ∘ v') (σ ∘ w) (σ ∘ w')
        ⟨_,_,_,y₂,y₃,y₄⟩ (σ c) (σ q) (σ h) (σ i) := by
  unfold above numerator denominator
  rw [map_mul, map_mul, map_mul,
    augmented_specialize φ σ hσ ha hf hc rfl
      (v := fun a => h * v a)
        (grade_mul (F := F) (a := 3) (b := 5) (c := h) (v := v) hh hv),
    augmented_specialize φ σ hσ hj h₃ hc rfl hv',
    augmented_specialize φ σ hσ ha hj hq rfl
      (v := fun a => i * w' a)
        (grade_mul (F := F) (a := 2) (b := 6) (c := i) (v := w') hi hw'),
    augmented_specialize φ σ hσ hf h₃ hq rfl hw]
  simp only [map_mul, Function.comp_def]

theorem below_specialize
    (h₂ : ∀ i, σ (x₂.val i) = y₂.val i) (h₄ : ∀ i, σ (x₄.val i) = y₄.val i) :
    φ (below f j a₈ v v' w w' ⟨_,_,_,x₂,x₃,x₄⟩ c q h i) =
      below f' j' b₈ (σ ∘ v) (σ ∘ v') (σ ∘ w) (σ ∘ w')
        ⟨_,_,_,y₂,y₃,y₄⟩ (σ c) (σ q) (σ h) (σ i) := by
  unfold below numerator denominator
  rw [map_mul, map_mul, map_mul,
    augmented_specialize φ σ hσ ha hf hc rfl
      (v := fun a => i * v' a)
        (grade_mul (F := F) (a := 2) (b := 6) (c := i) (v := v') hi hv'),
    augmented_specialize φ σ hσ hf h₂ hc rfl hv,
    augmented_specialize φ σ hσ ha hj hq rfl
      (v := fun a => h * w a)
        (grade_mul (F := F) (a := 3) (b := 5) (c := h) (v := w) hh hw),
    augmented_specialize φ σ hσ hj h₄ hq rfl hw']
  simp only [map_mul, Function.comp_def]

end WP.AlgebraicGeometry.MarkedCurves.Deligne.Symbol
