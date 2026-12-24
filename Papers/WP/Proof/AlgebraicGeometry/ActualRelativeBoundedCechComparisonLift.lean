import Papers.WP.Proof.AlgebraicGeometry.ActualRelativeBoundedCechLift

/-! Lifting degree-zero cycles across the degreewise comparison of bounded
Čech complexes. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory TensorProduct
open scoped TensorProduct

namespace WP.AlgebraicGeometry

variable {R : Type} [CommRing R] [IsLocalRing R]
local notation "κ" => IsLocalRing.ResidueField R

variable (C : CochainComplex (ModuleCat.{0} R) ℕ)

private abbrev d (n : ℕ) := ((C.d n (n + 1)).hom).lTensor κ

/-- A commuting bijective term comparison with the closed-fibre complex
transports the original bounded-complex lifting to closed-fibre cycles. -/
theorem exists_actualBoundedCechCycleLift_of_comparison
    (N : ℕ) (hN : ∀ n, N ≤ n → Subsingleton (C.X n))
    (hFlat : ∀ n, Module.Flat R (C.X n))
    (hFinite : ∀ n, Module.Finite R
      (LinearMap.ker ((C.d (n + 1) (n + 2)).hom) ⧸
        LinearMap.range (actualCechDifferentialToCycles C n)))
    (W : ℕ → Type) [∀ n, Zero (W n)]
    (δ : ∀ n, W n → W (n + 1))
    (u : ∀ n, (κ ⊗[R] C.X n) → W n)
    (h0 : ∀ n, u n 0 = 0)
    (hu : ∀ n, Function.Bijective (u n))
    (hc : ∀ (n : ℕ) (x : κ ⊗[R] C.X n), u (n + 1) (d C n x) = δ n (u n x))
    (hx : ∀ n, Function.Exact (δ n) (δ (n + 1)))
    (z : W 0) (hz : δ 0 z = 0) :
    ∃ w : LinearMap.ker ((C.d 0 1).hom), u 0 ((1 : κ) ⊗ₜ[R] w.val) = z := by
  have hExact (j : ℕ) : Function.Exact (d C j) (d C (j + 1)) := by
    intro x
    constructor
    · intro hzero
      have hzero' : δ (j + 1) (u (j + 1) x) = 0 := by
        rw [← hc, hzero, h0]
      obtain ⟨v,hv⟩ := (hx j _).mp hzero'
      obtain ⟨w,hw⟩ := (hu j).surjective v
      exact ⟨w,(hu (j + 1)).injective (by rw [hc,hw]; exact hv)⟩
    · rintro ⟨w,rfl⟩
      apply (hu (j + 2)).injective
      rw [hc, hc, h0]
      exact (hx j _).mpr ⟨u j w,rfl⟩
  obtain ⟨v,hv⟩ := (hu 0).surjective z
  have hv' : d C 0 v = 0 := by
    apply (hu 1).injective
    rw [hc,hv,h0]
    exact hz
  let z' : LinearMap.ker (d C 0) := ⟨v,hv'⟩
  obtain ⟨w,hw⟩ := exists_actualBoundedCechCycleLift C N hN hFlat hFinite hExact z'
  exact ⟨w,(congrArg (u 0) hw).trans hv⟩

end WP.AlgebraicGeometry
