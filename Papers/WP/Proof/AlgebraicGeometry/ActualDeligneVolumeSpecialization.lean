import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneSplitCorrection

/-! Specialization of determinant minors, allowing the complement to become
dependent. This uses only a homomorphism of graded section rings and frames
carried to frames. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.AlgebraicGeometry.MarkedCurves.ArbitraryLogarithmic

namespace WP.AlgebraicGeometry.MarkedCurves.Deligne.Symbol

variable {R : Type} [CommRing R] {a b d g k m n r s t l : ℕ}
    {F : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g n}

variable {T : Type} [CommRing T]
    {G : StableMarkedCurveFamily (Spec (CommRingCat.of T)) g n}
    (φ : R →+* T) (σ : ringOf F →+* ringOf G)
    (hσ : ∀ c, σ (algebraMap R (ringOf F) c) = algebraMap T (ringOf G) (φ c))

include hσ in
theorem volume_specialize {B : SectionBasis F m s} {A : SectionBasis G m s}
    (h : ∀ i, σ (B.val i) = A.val i)
    {v : Fin r → ringOf F} (hv : ∀ i, v i ∈ actualStablePowerPiece F m) :
    φ (volume B v) = volume A (fun i => σ (v i)) := by
  by_cases h₀ : r = s
  · subst s
    have hm (i) : RingHom.id (ringOf F) (v i) ∈ Submodule.span R (Set.range B.val) := by
      rw [B.span]
      exact hv i
    obtain ⟨M,hM⟩ := exists_records hm
    have he := hM.specialize φ σ σ (RingHom.id _) hσ rfl
    rw [funext h] at he
    rw [volume_eq B _ hM, volume_eq A _ he, RingHom.map_det]
    rfl
  simp [volume, h₀]

include hσ in
theorem augmented_specialize {B : SectionBasis F m s} {A : SectionBasis G m s}
    {x : SectionBasis F d r} {y : SectionBasis G d r}
    (h : ∀ i, σ (B.val i) = A.val i) (j : ∀ i, σ (x.val i) = y.val i)
    {c : ringOf F} (hc : c ∈ actualStablePowerPiece F a) (e : a + d = m)
    {v : Fin k → ringOf F} (hv : ∀ i, v i ∈ actualStablePowerPiece F m) :
    φ (volume B (augmented c x v)) =
      volume A (augmented (σ c) y (fun i => σ (v i))) := by
  have hm : ∀ i, augmented c x v i ∈ actualStablePowerPiece F m := by
    refine Fin.addCases (fun l => ?_) (fun l => ?_)
    · rw [augmented, Fin.addCases_left, ← e]
      exact SetLike.mul_mem_graded (A := actualStablePowerPiece F) hc (x.mem _)
    · rw [augmented, Fin.addCases_right]
      exact hv l
  rw [volume_specialize φ σ hσ h hm]
  congr 1
  funext i
  refine Fin.addCases (fun l => ?_) (fun l => ?_) i
  · simp only [augmented, Fin.addCases_left, map_mul, j]
  · simp only [augmented, Fin.addCases_right]

end WP.AlgebraicGeometry.MarkedCurves.Deligne.Symbol
