import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneResidueChartTransport
import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneGeometricIsoTransition

/-! The normalized determinant changes by the actual cotangent under marked isomorphisms. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves.Deligne

open WP.Geometry.Prestable WP.Geometry.SectionConormal WP.Geometry.SectionConormal.Comparison
open WP.Geometry.ModuleHomSheaf WP.Geometry.ModuleHomSheaf.Pullback

namespace Fresh

variable {R : Type} [CommRing R] {g n : ℕ}
    {F G : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g (n + 1)}
    (h : HasFiniteGeometricAutomorphisms (actualPrestableSelectedMarks Fin.castSuccEmb F))
    (k : HasFiniteGeometricAutomorphisms (actualPrestableSelectedMarks Fin.castSuccEmb G))
    (e : F ≅ G)

open ArbitraryLogarithmic

variable (x : Chart F h) (y : Chart G k)

local notation "a₀" => alongIso h k e
local notation "v₀" => Transport.target a₀ x y

open Sections

theorem scale_iso :
    (a₀).q x y * x.scale = y.scale := by
  have he := (a₀).scale_transport x y (𝟙 _) _ (alongIso_residue h k e)
  rw [Spec.preimage_id] at he
  exact Units.ext he

theorem normalized_iso_transition [Nontrivial R]
    {s : Triple (old F h)} {t : Triple (old G k)}
    (z : x.Upgrade s) (v : y.Upgrade t) :
    z.triple.transition v.triple e * x.scale ^ 2 * (y.scale ^ 2)⁻¹ =
      s.transition t (oldIso h k e) * (a₀).p x y := by
  rw [iso_transition h k e x y z v, ← scale_iso h k e x y, mul_pow]
  apply mul_inv_eq_iff_eq_mul.mpr
  ac_rfl

theorem forgetful_iso_formula [Nontrivial R]
    {s : Triple (old F h)} {t : Triple (old G k)}
    (z : x.Upgrade s) (v : y.Upgrade t) :
    let he : last G ≫ e.inv.iso.hom = 𝟙 _ ≫ last F :=
      (e.inv.marks (Fin.last n)).trans (Category.id_comp _).symm
    let u := conormalMap (last F) (last G) e.inv.iso.hom (𝟙 _) he
    (z.triple.transition v.triple e * x.scale ^ 2 * (y.scale ^ 2)⁻¹ : Rˣ).val =
      (s.transition t (oldIso h k e) : R) *
        y.psiRead (send (𝟙 _) u (U := ⊤) (V := ⊤) le_rfl (x.psiRead.symm 1)) := by
  intro he u
  rw [normalized_iso_transition h k e x y z v, Units.val_mul]
  exact congrArg ((s.transition t (oldIso h k e) : R) * ·)
    ((a₀).conormal_factor x y (𝟙 _) he).symm

end Fresh

end WP.AlgebraicGeometry.MarkedCurves.Deligne
