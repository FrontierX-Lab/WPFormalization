import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneRegularMarkedComparison
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexPointRegularValue

/-! The chart normalizing units compare the actual transitions at every complex point. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves.Deligne

open WP.Geometry.Prestable WP.Geometry.SectionConormal
open WP.Geometry.IntrinsicConormalMatching.Coherence

namespace Fresh

variable {R D : Type} [CommRing R] [CommRing D]
    [IsDomain R] [IsDomain D] [Algebra ℂ R] [Algebra ℂ D] {g n : ℕ}
    {F : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g (n + 1)}
    {G : StableMarkedCurveFamily (Spec (CommRingCat.of D)) g (n + 1)}
    (h : HasFiniteGeometricAutomorphisms (actualPrestableSelectedMarks Fin.castSuccEmb F))
    (k : HasFiniteGeometricAutomorphisms (actualPrestableSelectedMarks Fin.castSuccEmb G))
    (p : Spec (CommRingCat.of ℂ) ⟶ Spec (CommRingCat.of R))
    (q : Spec (CommRingCat.of ℂ) ⟶ Spec (CommRingCat.of D))
    (e : cartesianStableFamily F p ≅ cartesianStableFamily G q)
    (r : unit (Spec (CommRingCat.of R)) ≅ markedCotangent F (Fin.last n))
    (s : unit (Spec (CommRingCat.of D)) ≅ markedCotangent G (Fin.last n))
    (hr : 2 < 2 * g + n)
    (x : TripleFrame F) (y : TripleFrame (old F h))
    (z : TripleFrame G) (w : TripleFrame (old G k))

local notation "h₁" => stableTest h p
local notation "h₂" => stableTest k q
local notation "γ" => Scheme.ΓSpecIso (CommRingCat.of ℂ)

def comparisonSection : Γ(Spec (CommRingCat.of R), ⊤)ˣ :=
  Units.map (Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom.toMonoidHom
    (comparisonUnit h x y r hr)

theorem comparisonSection_at :
    complexPointEval p (comparisonSection h r hr x y).val =
      (Units.map (Spec.preimage p).hom.toMonoidHom (comparisonUnit h x y r hr)).val := by
  have H := Scheme.ΓSpecIso_naturality (Spec.preimage p)
  change (Spec.map (Spec.preimage p)).appTop ≫ (γ).hom =
    (Scheme.ΓSpecIso (CommRingCat.of R)).hom ≫ Spec.preimage p at H
  rw [Spec.map_preimage] at H
  unfold complexPointEval
  rw [H]
  exact (ConcreteCategory.congr_hom
    ((Scheme.ΓSpecIso (CommRingCat.of R)).inv_hom_id_assoc (Spec.preimage p))
    (comparisonUnit h x y r hr).val)

theorem complexComparison :
    ((x.read p).transition (z.read q) e).val *
        complexPointEval p (comparisonSection h r hr x y).val =
      ((y.read p).transition (w.read q) (oldIso h₁ h₂ e)).val *
        (γ).hom (markedCotangentTransition e.hom (Fin.last n) r s).val *
          complexPointEval q (comparisonSection k s hr z w).val := by
  rw [comparisonSection_at, comparisonSection_at]
  exact congrArg Units.val
    (mul_inv_eq_iff_eq_mul.mp (regularComparison h k p q e r s hr x y z w))

end Fresh

end WP.AlgebraicGeometry.MarkedCurves.Deligne
