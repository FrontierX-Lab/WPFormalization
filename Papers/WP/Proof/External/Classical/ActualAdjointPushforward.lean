import Papers.WP.Proof.External.Classical.ActualTrinionForgetfulMaps

/-! Construct a cohomological pushforward by Poincaré duality on the base.
There is no nondegeneracy assumption on the total space. -/

noncomputable section
set_option autoImplicit false
universe u

namespace WP.External.TopPairing

variable {R S : Type u} [CommRing R] [Algebra ℝ R] [CommRing S] [Algebra ℝ S]

/-- The bilinear form uses exactly the given integral. -/
def productPairing (I : R →ₗ[ℝ] ℝ) : LinearMap.BilinForm ℝ R where
  toFun x := I.comp (LinearMap.mul ℝ R x)
  map_add' x y := by
    ext a
    change I ((x + y) * a) = I (x * a) + I (y * a)
    rw [add_mul, map_add]
  map_smul' r x := by
    ext a
    change I ((r • x) * a) = r • I (x * a)
    rw [smul_mul_assoc, map_smul]

variable [FiniteDimensional ℝ R] (I : R →ₗ[ℝ] ℝ) (J : S →ₗ[ℝ] ℝ)
    (h : (productPairing I).Nondegenerate) (f : R →ₐ[ℝ] S)

/-- The adjoint of pullback for integration against products. -/
def adjointPush : S →ₗ[ℝ] R :=
  ((productPairing I).toDual h).symm.toLinearMap.comp
    ((productPairing J).compl₂ f.toLinearMap)

theorem adjointPush_pairing (x : S) (a : R) :
    I (adjointPush I J h f x * a) = J (x * f a) := by
  let e := (productPairing I).toDual h
  exact DFunLike.congr_fun (e.apply_symm_apply ((productPairing J x).comp f.toLinearMap)) a

theorem adjointPush_eq (x : S) (b : R) (t : ∀ a, J (x * f a) = I (b * a)) :
    adjointPush I J h f x = b := by
  apply ((productPairing I).toDual h).injective
  apply LinearMap.ext
  intro a
  exact (adjointPush_pairing I J h f x a).trans (t a)

theorem adjointPush_integral (x : S) : J x = I (adjointPush I J h f x) := by
  simpa only [map_one, mul_one] using (adjointPush_pairing I J h f x 1).symm

theorem adjointPush_projection (x : S) (a : R) :
    adjointPush I J h f (x * f a) = adjointPush I J h f x * a := by
  apply adjointPush_eq
  intro b
  rw [mul_assoc, mul_assoc, adjointPush_pairing, map_mul f]

end WP.External.TopPairing
