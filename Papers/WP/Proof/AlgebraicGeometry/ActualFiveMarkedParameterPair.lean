import Papers.WP.Proof.AlgebraicGeometry.ActualFiveMarkedAffineParameter

/-! The affine two-parameter family at a three-component rational curve. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open WP.Geometry WP.Geometry.RelativeP1
open WP.AlgebraicGeometry.UniversalSmoothing

namespace WP.AlgebraicGeometry.MarkedCurves.FiveChart

variable (K : Type) [Field K]


variable {R : Type} [CommRing R] (φ : K →+* R) (t : Fin 2 → R)

def Valid : Prop := IsUnit (t 0 - 1) ∧ IsUnit (t 1 - 1) ∧ IsUnit (t 0 * t 1 - 1)

theorem valid_coord : Valid (coord K) := units K

theorem valid_map (f : Ring K →+* R) : Valid (fun i => f (coord K i)) := by
  have hu := units K
  unfold Valid
  simpa only [map_sub, map_mul, map_one] using
    And.intro (hu.1.map f) (And.intro (hu.2.1.map f) (hu.2.2.map f))

theorem unit_delta (h : Valid t) : IsUnit (MvPolynomial.eval₂Hom φ t (delta K)) := by
  simpa [delta] using (h.1.mul h.2.1).mul h.2.2

def evaluate (h : Valid t) : Ring K →+* R :=
  IsLocalization.Away.lift (delta K) (unit_delta K φ t h)

theorem evaluate_coord (h : Valid t) (i : Fin 2) : evaluate K φ t h (coord K i) = t i := by
  rw [evaluate, coord, IsLocalization.Away.lift_eq]
  simp

theorem evaluate_ground (h : Valid t) : (evaluate K φ t h).comp (algebraMap K (Ring K)) = φ := by
  apply RingHom.ext
  intro x
  rw [IsScalarTower.algebraMap_eq K (Plane K) (Ring K), RingHom.comp_apply, RingHom.comp_apply,
    evaluate, IsLocalization.Away.lift_eq]
  exact MvPolynomial.eval₂Hom_C _ _ _

theorem hom_ext {f g : Ring K →+* R}
    (hc : f.comp (algebraMap K (Ring K)) = g.comp (algebraMap K (Ring K)))
    (ht : ∀ i, f (coord K i) = g (coord K i)) : f = g := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (delta K))
  apply MvPolynomial.ringHom_ext
  · intro x
    rw [IsScalarTower.algebraMap_eq K (Plane K) (Ring K)] at hc
    exact RingHom.congr_fun hc x
  exact ht

/-- The affine parameter scheme represents admissible pairs over every ring. -/
theorem parameter_pair (h : Valid t) :
    ∃! f : Ring K →+* R, f.comp (algebraMap K (Ring K)) = φ ∧ ∀ i, f (coord K i) = t i := by
  refine ⟨evaluate K φ t h, ⟨evaluate_ground K φ t h, evaluate_coord K φ t h⟩, ?_⟩
  intro g hg
  exact hom_ext K (hg.1.trans (evaluate_ground K φ t h).symm)
    fun i => (hg.2 i).trans (evaluate_coord K φ t h i).symm

theorem evaluate_polynomial (h : Valid t) (i : Fin 2) :
    (evaluate K φ t h).comp (polynomial K i) = Polynomial.eval₂RingHom φ (t i) := by
  apply Polynomial.ringHom_ext'
  · apply RingHom.ext
    intro x
    have hc := RingHom.congr_fun (coefficient K i) x
    change polynomial K i (Polynomial.C x) = _ at hc
    change evaluate K φ t h (polynomial K i (Polynomial.C x)) = Polynomial.eval₂ φ (t i) _
    rw [hc, ← RingHom.comp_apply, evaluate_ground, Polynomial.eval₂_C]
  change evaluate K φ t h (polynomial K i Polynomial.X) = Polynomial.eval₂ φ (t i) Polynomial.X
  rw [Polynomial.eval₂_X]
  change evaluate K φ t h (BaseChange.scalarValue K (Ring K) (polynomial K i)) = _
  rw [parameter_eq, evaluate_coord]

end WP.AlgebraicGeometry.MarkedCurves.FiveChart
