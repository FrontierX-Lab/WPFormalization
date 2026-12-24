import Papers.WP.Proof.AlgebraicGeometry.ActualOnePointWeierstrassMarkedRescaleUniqueness
import Papers.WP.Proof.AlgebraicGeometry.ActualOnePointWeierstrassMarkedIsoScalar

/-! The unique unit of the original marked arrow respects the original scalar changes. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace WP.AlgebraicGeometry.MarkedCurves.WeierstrassProjective

variable {R S : Type} [CommRing R] [CommRing S] [Algebra R S] {A B A' B' A'' B'' : R}

/-- The same actual marked isomorphism is realised by the image of its unit after base change. -/
theorem RealisesMarkedCubicIso.scalarChange {e : MarkedCubicIso R A B A' B'} {u : Rˣ}
    (h : RealisesMarkedCubicIso e u) :
    RealisesMarkedCubicIso (markedCubicIsoScalarChange (S := S) e)
      (u.map (algebraMap R S).toMonoidHom) := by
  obtain ⟨hA, hB, hu⟩ := h
  let v := u.map (algebraMap R S).toMonoidHom
  have hA' : (v : S) ^ 4 * algebraMap R S A = algebraMap R S A' := by
    change (algebraMap R S (u : R)) ^ 4 * algebraMap R S A = algebraMap R S A'
    rw [← map_pow, ← map_mul, hA]
  have hB' : (v : S) ^ 6 * algebraMap R S B = algebraMap R S B' := by
    change (algebraMap R S (u : R)) ^ 6 * algebraMap R S B = algebraMap R S B'
    rw [← map_pow, ← map_mul, hB]
  have hpow (n : ℕ) : (v : S) ^ n = algebraMap R S ((u : R) ^ n) := by
    change (algebraMap R S (u : R)) ^ n = algebraMap R S ((u : R) ^ n)
    exact (map_pow (algebraMap R S) (u : R) n).symm
  refine ⟨hA', hB', ?_⟩
  apply markedCubicIso_affineAlgEquiv_injective
  apply zChartAlgebra_equiv_ext
  · rw [projectiveRescale_affineX, hpow]
    have hx := RingHom.congr_fun (markedCubicIso_affineAlgEquiv_scalarChange (S := S) e)
      (zChartAlgebraX A' B')
    change zChartAlgebraScalarMap (algebraMap R S) A B
        (markedCubicIso_affineAlgEquiv R A B A' B' e (zChartAlgebraX A' B')) =
      markedCubicIso_affineAlgEquiv S _ _ _ _ (markedCubicIsoScalarChange (S := S) e)
        (zChartAlgebraScalarMap (algebraMap R S) A' B' (zChartAlgebraX A' B')) at hx
    rw [← hu, projectiveRescale_affineX, map_mul, zChartAlgebraScalarMap_ground,
      zChartAlgebraScalarMap_x, zChartAlgebraScalarMap_x] at hx
    simpa only [hu] using hx
  · rw [projectiveRescale_affineY, hpow]
    have hy := RingHom.congr_fun (markedCubicIso_affineAlgEquiv_scalarChange (S := S) e)
      (zChartAlgebraY A' B')
    change zChartAlgebraScalarMap (algebraMap R S) A B
        (markedCubicIso_affineAlgEquiv R A B A' B' e (zChartAlgebraY A' B')) =
      markedCubicIso_affineAlgEquiv S _ _ _ _ (markedCubicIsoScalarChange (S := S) e)
        (zChartAlgebraScalarMap (algebraMap R S) A' B' (zChartAlgebraY A' B')) at hy
    rw [← hu, projectiveRescale_affineY, map_mul, zChartAlgebraScalarMap_ground,
      zChartAlgebraScalarMap_y, zChartAlgebraScalarMap_y] at hy
    simpa only [hu] using hy

/-- The original marked arrow determines a unique unit even for an arbitrary coefficient ring. -/
def originalMarkedCubicIsoUnit (e : MarkedCubicIso R A B A' B')
    (h₂ : IsUnit (2 : R)) (h₃ : IsUnit (3 : R)) : Rˣ :=
  (existsUnique_projectiveRescaleMarkedCubicIso_overRing e h₂ h₃).choose

theorem originalMarkedCubicIsoUnit_realises (e : MarkedCubicIso R A B A' B')
    (h₂ : IsUnit (2 : R)) (h₃ : IsUnit (3 : R)) :
    RealisesMarkedCubicIso e (originalMarkedCubicIsoUnit e h₂ h₃) :=
  (existsUnique_projectiveRescaleMarkedCubicIso_overRing e h₂ h₃).choose_spec.1

theorem originalMarkedCubicIsoUnit_eq {e : MarkedCubicIso R A B A' B'} {u : Rˣ}
    (h₂ : IsUnit (2 : R)) (h₃ : IsUnit (3 : R)) (hu : RealisesMarkedCubicIso e u) :
    originalMarkedCubicIsoUnit e h₂ h₃ = u :=
  ((existsUnique_projectiveRescaleMarkedCubicIso_overRing e h₂ h₃).choose_spec.2 u hu).symm

/-- The actual marked-unit assignment commutes with arbitrary scalar change. -/
theorem originalMarkedCubicIsoUnit_scalarChange (e : MarkedCubicIso R A B A' B')
    (h₂ : IsUnit (2 : R)) (h₃ : IsUnit (3 : R))
    (k₂ : IsUnit (2 : S)) (k₃ : IsUnit (3 : S)) :
    originalMarkedCubicIsoUnit (markedCubicIsoScalarChange (S := S) e) k₂ k₃ =
      (originalMarkedCubicIsoUnit e h₂ h₃).map (algebraMap R S).toMonoidHom :=
  originalMarkedCubicIsoUnit_eq k₂ k₃
    (originalMarkedCubicIsoUnit_realises e h₂ h₃).scalarChange

/-- The unit assignment sends the actual composition of original marked arrows to the product. -/
theorem originalMarkedCubicIsoUnit_trans (e : MarkedCubicIso R A B A' B')
    (f : MarkedCubicIso R A' B' A'' B'') (h₂ : IsUnit (2 : R)) (h₃ : IsUnit (3 : R)) :
    originalMarkedCubicIsoUnit (e.trans f) h₂ h₃ =
      originalMarkedCubicIsoUnit f h₂ h₃ * originalMarkedCubicIsoUnit e h₂ h₃ :=
  originalMarkedCubicIsoUnit_eq h₂ h₃
    ((originalMarkedCubicIsoUnit_realises e h₂ h₃).trans
      (originalMarkedCubicIsoUnit_realises f h₂ h₃))

/-- A genuine ordered cocycle of marked arrows gives the contravariant weighted-unit cocycle. -/
theorem originalMarkedCubicIsoUnit_inv_cocycle
    (e : MarkedCubicIso R A B A' B') (f : MarkedCubicIso R A' B' A'' B'')
    (g : MarkedCubicIso R A B A'' B'') (h : e.trans f = g)
    (h₂ : IsUnit (2 : R)) (h₃ : IsUnit (3 : R)) :
    (originalMarkedCubicIsoUnit e h₂ h₃)⁻¹ * (originalMarkedCubicIsoUnit f h₂ h₃)⁻¹ =
      (originalMarkedCubicIsoUnit g h₂ h₃)⁻¹ := by
  rw [← h, originalMarkedCubicIsoUnit_trans, mul_inv_rev]

section ExplicitCoefficientMap

omit [Algebra R S] in
/-- The true scalar change along a specified coefficient-ring homomorphism. -/
def markedCubicIsoScalarChangeOfHom (φ : R →+* S) (e : MarkedCubicIso R A B A' B') :
    MarkedCubicIso S (φ A) (φ B) (φ A') (φ B') := by
  letI := φ.toAlgebra
  exact markedCubicIsoScalarChange (S := S) e

omit [Algebra R S] in
/-- The original unit follows the specified homomorphism, including on each separate tensor leg. -/
theorem originalMarkedCubicIsoUnit_scalarChangeOfHom (φ : R →+* S)
    (e : MarkedCubicIso R A B A' B') (h₂ : IsUnit (2 : R)) (h₃ : IsUnit (3 : R))
    (k₂ : IsUnit (2 : S)) (k₃ : IsUnit (3 : S)) :
    originalMarkedCubicIsoUnit (markedCubicIsoScalarChangeOfHom φ e) k₂ k₃ =
      (originalMarkedCubicIsoUnit e h₂ h₃).map φ.toMonoidHom := by
  let : Algebra R S := φ.toAlgebra
  exact originalMarkedCubicIsoUnit_scalarChange e h₂ h₃ k₂ k₃

end ExplicitCoefficientMap

end WP.AlgebraicGeometry.MarkedCurves.WeierstrassProjective
