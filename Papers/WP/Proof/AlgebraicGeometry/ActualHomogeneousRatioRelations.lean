import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-! Homogeneous relations suffice to construct maps on the affine
ratio charts of a projective linear system. -/

noncomputable section
set_option autoImplicit false

open MvPolynomial

namespace WP.AlgebraicGeometry.MarkedCurves

variable {R ι : Type} [CommRing R] (L : MvPolynomial ι R)

private theorem homogenize (hL : L.IsHomogeneous 1) (p : MvPolynomial ι R) :
    ∃ n : ℕ, ∃ q : MvPolynomial ι R, q.IsHomogeneous n ∧
      ∀ (A : Type) [CommRing A] [Algebra R A] (x y : ι → A),
        (∀ i, x i = aeval x L * y i) → aeval x q = aeval x L ^ n * aeval y p := by
  induction p using MvPolynomial.induction_on with
  | C r =>
    refine ⟨0, C r, isHomogeneous_C _ _, ?_⟩
    intro A _ _ x y _
    rw [pow_zero, one_mul, aeval_C, aeval_C]
  | add p q hp hq =>
    obtain ⟨m, a, ha, hea⟩ := hp
    obtain ⟨n, b, hb, heb⟩ := hq
    have h₁ : (a * L ^ n).IsHomogeneous (m + n) := by
      simpa only [one_mul] using ha.mul (hL.pow n)
    have h₂ : (L ^ m * b).IsHomogeneous (m + n) := by
      simpa only [one_mul] using (hL.pow m).mul hb
    refine ⟨m + n, _, h₁.add h₂, ?_⟩
    intro A _ _ x y h
    rw [map_add, map_add, map_mul, map_mul, map_pow, map_pow, hea A x y h,
      heb A x y h, pow_add, mul_add]
    congr 1 <;> ac_rfl
  | mul_X p i hp =>
    obtain ⟨m, a, ha, he⟩ := hp
    refine ⟨m + 1, _, ha.mul (isHomogeneous_X R i), ?_⟩
    intro A _ _ x y h
    rw [map_mul, map_mul, aeval_X, aeval_X, he A x y h, h i, pow_succ]
    ac_rfl

variable {A B D E : Type} [CommRing A] [CommRing B] [CommRing D] [CommRing E]
    [Algebra R A] [Algebra R B] [Algebra R D] [Algebra R E]
    (x : ι → A) (y : ι → B) (u : ι → D) (v : ι → E)
    (j : A →ₐ[R] D) (k : B →ₐ[R] E)

private theorem comparison (a : ι → A) (b : ι → D) (f : A →ₐ[R] D)
    (h : ∀ i, f (a i) = f (aeval a L) * b i)
    (p q : MvPolynomial ι R) (n : ℕ)
    (hc : ∀ (Y : Type) [CommRing Y] [Algebra R Y] (z t : ι → Y),
      (∀ i, z i = aeval z L * t i) → aeval z q = aeval z L ^ n * aeval t p) :
    f (aeval a q) = f (aeval a L) ^ n * aeval b p := by
  rw [comp_aeval_apply, comp_aeval_apply]
  exact hc D (fun i => f (a i)) b (by simpa only [comp_aeval_apply] using h)

/-- A ratio relation on the original chart holds on the new chart
as soon as all positive homogeneous relations are preserved. -/
theorem actualHomogeneousRatioRelation
    (hL : L.IsHomogeneous 1)
    (hx : ∀ i, j (x i) = j (aeval x L) * u i)
    (hy : ∀ i, k (y i) = k (aeval y L) * v i)
    (hj : ∀ a, j a = 0 → ∃ l : ℕ, aeval x L ^ l * a = 0)
    (hk : IsUnit (k (aeval y L)))
    (hr : ∀ n : ℕ, 0 < n → ∀ p : MvPolynomial ι R,
      p.IsHomogeneous n → aeval x p = 0 → aeval y p = 0)
    (p : MvPolynomial ι R) (hp : aeval u p = 0) : aeval v p = 0 := by
  obtain ⟨n, q, hq, hc⟩ := homogenize L hL p
  have hz := comparison L x u j hx p q n hc
  rw [hp, mul_zero] at hz
  obtain ⟨l, hl⟩ := hj _ hz
  have hd : (L ^ (l + 1) * q).IsHomogeneous (l + 1 + n) := by
    simpa only [one_mul] using (hL.pow (l + 1)).mul hq
  have h₀ : aeval x (L ^ (l + 1) * q) = 0 := by
    rw [map_mul, map_pow, pow_succ', mul_assoc, hl, mul_zero]
  have h₁ := congrArg k (hr _ (Nat.add_pos_left (Nat.succ_pos l) n) _ hd h₀)
  rw [map_mul, map_pow, map_mul, map_pow, comparison L y v k hy p q n hc,
    map_zero] at h₁
  apply (hk.pow n).mul_left_cancel
  rw [mul_zero]
  exact (hk.pow (l + 1)).mul_left_cancel (h₁.trans (mul_zero _).symm)

/-- The map on the original affine chart exists uniquely and carries
each of the chosen coordinate ratios to the corresponding test ratio. -/
theorem existsUnique_actualHomogeneousRatioMap
    {D₀ E₀ : Type} [CommRing D₀] [CommRing E₀] [Algebra R D₀] [Algebra R E₀]
    (u₀ : ι → D₀) (v₀ : ι → E₀)
    (iD : D₀ →ₐ[R] D) (iE : E₀ →ₐ[R] E) (hiE : Function.Injective iE)
    (hL : L.IsHomogeneous 1)
    (hx : ∀ i, j (x i) = j (aeval x L) * iD (u₀ i))
    (hy : ∀ i, k (y i) = k (aeval y L) * iE (v₀ i))
    (hj : ∀ a, j a = 0 → ∃ l : ℕ, aeval x L ^ l * a = 0)
    (hk : IsUnit (k (aeval y L)))
    (hr : ∀ n : ℕ, 0 < n → ∀ p : MvPolynomial ι R,
      p.IsHomogeneous n → aeval x p = 0 → aeval y p = 0)
    (hs : Function.Surjective (aeval (R := R) u₀)) :
    ∃! f : D₀ →ₐ[R] E₀, ∀ i, f (u₀ i) = v₀ i := by
  let a := aeval (R := R) u₀
  let b := aeval (R := R) v₀
  have h : RingHom.ker a.toRingHom ≤ RingHom.ker b.toRingHom := by
    intro p hp
    change aeval u₀ p = 0 at hp
    change aeval v₀ p = 0
    apply hiE
    rw [map_zero, comp_aeval_apply]
    apply actualHomogeneousRatioRelation L x y (fun i => iD (u₀ i)) _ j k hL hx hy hj hk hr p
    rw [← comp_aeval_apply, hp, map_zero]
  let f := AlgHom.liftOfSurjective a hs b h
  have hf (p : MvPolynomial ι R) : f (a p) = b p :=
    AlgHom.liftOfSurjective_apply a hs b h p
  refine ⟨f, fun i => ?_, ?_⟩
  · simpa only [a, b, aeval_X] using hf (X i)
  · intro g hg
    have e : g.comp a = b := by
      apply MvPolynomial.algHom_ext
      intro i
      simp only [a, b, AlgHom.comp_apply, aeval_X, hg]
    apply AlgHom.ext
    intro z
    obtain ⟨p, rfl⟩ := hs z
    exact (DFunLike.congr_fun e p).trans (hf p).symm

end WP.AlgebraicGeometry.MarkedCurves
