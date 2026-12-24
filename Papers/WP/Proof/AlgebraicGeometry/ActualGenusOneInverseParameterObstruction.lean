import Papers.WP.Proof.AlgebraicGeometry.ActualGenusOneCartierSimplePoleObstruction

/-! The original inverse marked parameter is a nonzero two-open obstruction. -/

noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory TopologicalSpace
open WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry.MarkedCurves

variable {K : Type} [Field K] {X : Scheme.{0}} [IsIntegral X]

/-- In arithmetic genus one the inverse original marked parameter does not lie in the
image of the original two-open differential. -/
theorem actualGenusOne_inverseParameter_not_mem_twoOpenDifference_range
    (q : X ⟶ Spec (CommRingCat.of K)) [IsProper q]
    [Module.Finite K (nativeStructureCohomology q 1)]
    (hDim : topologicalKrullDim X = 1)
    (hGenus : Module.finrank K (nativeStructureCohomology q 1) = 1)
    (U V : X.Opens) (hU : IsAffineOpen U) (hCov : U ⊔ V = ⊤)
    (j : Spec (CommRingCat.of K) ⟶ U.toScheme) (hj : j ≫ U.ι ≫ q = 𝟙 _)
    (hV : (V : Set X) = (Set.range (j ≫ U.ι))ᶜ)
    (t : Γ(X, U)) (hKer : RingHom.ker (U.topIso.inv ≫ j.appTop).hom = Ideal.span {t})
    (w : Γ(X, U ⊓ V)) (hInv : actualPoleRestrict (show U ⊓ V ≤ U from inf_le_left) t * w = 1)
    (d : Γ(X, U) × Γ(X, V) → Γ(X, U ⊓ V))
    (hDiff : ∀ a f, d (a, f) = actualPoleRestrict (show U ⊓ V ≤ V from inf_le_right) f -
      actualPoleRestrict (show U ⊓ V ≤ U from inf_le_left) a) : w ∉ Set.range d := by
  let r := (actualPoleRestrict (show U ⊓ V ≤ U from inf_le_left)).hom
  let s := (actualPoleRestrict (show U ⊓ V ≤ V from inf_le_right)).hom
  rintro ⟨⟨a, f⟩, hd⟩
  have h := (hDiff a f).symm.trans hd
  apply actualGenusOneCartierPoint_not_exists_normalizedSimplePole q hDim hGenus
    U V hU hCov j hj hV t hKer
  refine ⟨a, f, ?_⟩
  change r t ^ 1 * s f = r (1 + t * a)
  change s f - r a = w at h
  change r t * w = 1 at hInv
  rw [pow_one, sub_eq_iff_eq_add.mp h, mul_add, hInv, map_add, map_one, map_mul]

end WP.AlgebraicGeometry.MarkedCurves
