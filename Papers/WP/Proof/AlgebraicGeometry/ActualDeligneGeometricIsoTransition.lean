import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneMarkedLogarithmicFactor
import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneFreshIsoDeterminant

/-! The change of determinant factors through the two actual line maps at the section. -/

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

theorem geometric_iso_transition [Nontrivial R]
    {s : Triple (old F h)} {t : Triple (old G k)}
    (z : x.Upgrade s) (v : y.Upgrade t) :
    let he : last G ≫ e.inv.iso.hom = 𝟙 _ ≫ last F :=
      (e.inv.marks (Fin.last n)).trans (Category.id_comp _).symm
    let r := induced (last F) (last G) e.inv.iso.hom (𝟙 _) he
        (actualStableCanonicalLogarithmicLine_familyIso_arbitraryBase
          (F := F) (H := G) e.inv).hom
    let u := conormalMap (last F) (last G) e.inv.iso.hom (𝟙 _) he
    (z.triple.transition v.triple e : R) =
      (s.transition t (oldIso h k e) : R) *
        (y.logRead (send (𝟙 _) r (U := ⊤) (V := ⊤) le_rfl (x.logRead.symm 1)) ^ 2 *
          y.psiRead (send (𝟙 _) u (U := ⊤) (V := ⊤) le_rfl (x.psiRead.symm 1))) := by
  intro he r u
  let tr := alongIso h k e
  have hq := tr.log_factor x y (𝟙 _) he
  have hp := tr.conormal_factor x y (𝟙 _) he
  rw [iso_transition h k e x y z v, Units.val_mul, Units.val_mul]
  exact congrArg (fun w : R => (s.transition t (oldIso h k e) : R) * w)
    (congrArg₂ (fun a b : R => a ^ 2 * b) hq.symm hp.symm)

end Fresh

end WP.AlgebraicGeometry.MarkedCurves.Deligne
