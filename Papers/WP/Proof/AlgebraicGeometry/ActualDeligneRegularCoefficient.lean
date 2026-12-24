import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneTripleTransport
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexPointRegularValue

/-! Regular determinant coefficients and their values on actual complex points. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.AlgebraicGeometry.MarkedCurves.ArbitraryLogarithmic

namespace WP.AlgebraicGeometry.MarkedCurves.Deligne

variable {R T D : Type} [CommRing R] [CommRing T] [CommRing D]
variable {S W : Scheme.{0}} {g n d r : ℕ}


variable {F G H : StableMarkedCurveFamily S g n}

local notation "ground" => Spec (CommRingCat.of ℂ)

namespace TripleFrame

variable (x : TripleFrame F) (y : TripleFrame G) (a : F ≅ G)

def value (p : Spec (CommRingCat.of R) ⟶ S) : Rˣ :=
  (x.read p).transition (y.read p) (changedIso a p)

theorem value_pull (p : Spec (CommRingCat.of R) ⟶ S)
    (v : Spec (CommRingCat.of T) ⟶ Spec (CommRingCat.of R)) :
    Units.map (Spec.preimage v).hom.toMonoidHom (x.value y a p) =
      x.value y a (v ≫ p) :=
  x.overlap y p p (changedIso a p) v (changedIso a (v ≫ p)) (direct_square a p v)

variable [IsAffine S]

def coefficient : Γ(S, ⊤)ˣ :=
  x.value y a S.isoSpec.inv

theorem value_eval (w : ground ⟶ S) :
    complexPointEval w (x.coefficient y a).val = (x.value y a w).val := by
  let v := w.appTop ≫ (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom
  have he : Spec.map v = w ≫ S.isoSpec.hom := by
    change Spec.map v = w ≫ S.toSpecΓ
    unfold v
    rw [Scheme.toSpecΓ_naturality, Spec.map_comp, SpecMap_ΓSpecIso_hom]
  have h := x.value_pull y a S.isoSpec.inv (Spec.map v)
  rw [Spec.preimage_map, he, Category.assoc, Iso.hom_inv_id, Category.comp_id] at h
  exact congrArg Units.val h

end TripleFrame

end WP.AlgebraicGeometry.MarkedCurves.Deligne
