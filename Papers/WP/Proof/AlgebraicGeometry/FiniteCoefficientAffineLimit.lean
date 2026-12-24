import Mathlib.AlgebraicGeometry.AffineTransitionLimit
import Papers.WP.Proof.AlgebraicGeometry.FiniteCoefficientSmoothAffineModels

/-! Every affine scheme over a field is the actual cofiltered limit of the
affine schemes defined by its finite coefficient subalgebras. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

namespace WP.AlgebraicGeometry.MarkedCurves

variable (K R : Type) [Field K] [CommRing R] [Algebra K R]

/-- The direct diagram of literal finitely generated coefficient subalgebras. -/
def affineFiniteCoefficientRingDiagram : Finset R ⥤ CommRingCat where
  obj s := CommRingCat.of (affineFiniteCoefficientAlgebra K R s)
  map {s t} f :=
    let h : (s : Set R) ⊆ (t : Set R) := f.le
    CommRingCat.ofHom (Subalgebra.inclusion (Algebra.adjoin_mono h)).toRingHom
  map_id _ := CommRingCat.hom_ext <| RingHom.ext fun _ => rfl
  map_comp _ _ := CommRingCat.hom_ext <| RingHom.ext fun _ => rfl

/-- The inclusions into the actual base ring form a cocone. -/
def affineFiniteCoefficientRingCocone : Cocone (affineFiniteCoefficientRingDiagram K R) where
  pt := CommRingCat.of R
  ι := {
    app := fun s => CommRingCat.ofHom (affineFiniteCoefficientAlgebra K R s).val.toRingHom
    naturality := fun _ _ _ => CommRingCat.hom_ext <| RingHom.ext fun _ => rfl }

private abbrev singletonCoefficient (x : R) :
    affineFiniteCoefficientAlgebra K R ({x} : Finset R) :=
  ⟨x, Algebra.subset_adjoin (by simp)⟩

private def coefficientColimitComparison [DecidableEq R] :
    colimit (affineFiniteCoefficientRingDiagram K R) ⟶ CommRingCat.of R :=
  colimit.desc _ (affineFiniteCoefficientRingCocone K R)

private theorem coefficientColimitComparison_apply [DecidableEq R] (s : Finset R)
    (x : affineFiniteCoefficientAlgebra K R s) :
    coefficientColimitComparison K R
      ((colimit.ι (affineFiniteCoefficientRingDiagram K R) s) x) = (x : R) :=
  ConcreteCategory.congr_hom (colimit.ι_desc (affineFiniteCoefficientRingCocone K R) s) x

private theorem coefficientColimitComparison_injective [DecidableEq R] :
    Function.Injective (coefficientColimitComparison K R) := by
  intro x y hxy
  let D := affineFiniteCoefficientRingDiagram K R
  let φ := coefficientColimitComparison K R
  obtain ⟨s, a, rfl⟩ := Concrete.colimit_exists_rep D x
  obtain ⟨t, b, rfl⟩ := Concrete.colimit_exists_rep D y
  let u := s ⊔ t
  let f : s ⟶ u := homOfLE le_sup_left
  let g : t ⟶ u := homOfLE le_sup_right
  let af : affineFiniteCoefficientAlgebra K R u := (D.map f) a
  let bg : affineFiniteCoefficientAlgebra K R u := (D.map g) b
  have hf : (colimit.ι D u) af = (colimit.ι D s) a :=
    ConcreteCategory.congr_hom (colimit.w D f) a
  have hg : (colimit.ι D u) bg = (colimit.ι D t) b :=
    ConcreteCategory.congr_hom (colimit.w D g) b
  have he : φ ((colimit.ι D u) af) = φ ((colimit.ι D u) bg) := by
    rw [hf, hg]
    exact hxy
  have h₀ : af = bg := Subtype.ext ((coefficientColimitComparison_apply K R u af).symm.trans
    (he.trans (coefficientColimitComparison_apply K R u bg)))
  exact hf.symm.trans ((congrArg (colimit.ι D u) h₀).trans hg)

private theorem coefficientColimitComparison_surjective [DecidableEq R] :
    Function.Surjective (coefficientColimitComparison K R) := by
  intro x
  exact ⟨(colimit.ι (affineFiniteCoefficientRingDiagram K R) ({x} : Finset R))
    (singletonCoefficient K R x), coefficientColimitComparison_apply K R _
      (singletonCoefficient K R x)⟩

/-- The literal original base ring is the colimit of the finite coefficient
subalgebras, including its original comparison maps. -/
def affineFiniteCoefficientRingCocone_isColimit :
    IsColimit (affineFiniteCoefficientRingCocone K R) := by
  classical
  let φ := coefficientColimitComparison K R
  let : IsIso φ := (ConcreteCategory.isIso_iff_bijective φ).mpr
    ⟨coefficientColimitComparison_injective K R, coefficientColimitComparison_surjective K R⟩
  exact IsColimit.ofIsoColimit (colimit.isColimit _)
    (Cocone.ext (asIso φ) (colimit.ι_desc (affineFiniteCoefficientRingCocone K R)))

/-- Every finite affine coefficient stage is Noetherian. -/
theorem affineFiniteCoefficientAlgebra_isNoetherian (s : Finset R) :
    IsNoetherianRing (affineFiniteCoefficientAlgebra K R s) := by
  let : Algebra.FiniteType K (affineFiniteCoefficientAlgebra K R s) :=
    Algebra.FiniteType.adjoin_of_finite (Finset.finite_toSet s)
  exact Algebra.FiniteType.isNoetherianRing K _

/-- The original affine scheme with its actual maps to the finite stages. -/
def affineFiniteCoefficientSchemeCone :
    Cone ((affineFiniteCoefficientRingDiagram K R).op ⋙ Scheme.Spec) :=
  Scheme.Spec.mapCone (affineFiniteCoefficientRingCocone K R).op

/-- The original affine scheme is the inverse limit along the actual
coefficient inclusions. -/
def affineFiniteCoefficientSchemeCone_isLimit :
    IsLimit (affineFiniteCoefficientSchemeCone K R) :=
  isLimitOfPreserves Scheme.Spec (affineFiniteCoefficientRingCocone_isColimit K R).op

end WP.AlgebraicGeometry.MarkedCurves
