import Papers.WP.Proof.AlgebraicGeometry.ActualValuedControlledModels

/-! Ordered extension with the marked sequence of modifications. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Polynomial TopologicalSpace
open WP.Geometry WP.AlgebraicGeometry.UniversalSmoothing
open scoped WP.Geometry.RelativeP1 WP.AlgebraicGeometry.UniversalSmoothing.BaseChange
  WP.AlgebraicGeometry.UniversalSmoothing.ActualOverlaps

namespace WP.AlgebraicGeometry.MarkedCurves.SepTree

variable {R : Type} [CommRing R] {S T U V W Y Z : Scheme.{0}}
local notation "B" => Spec (CommRingCat.of R)
local notation "A" => Spec (CommRingCat.of (Polynomial R))

open RelativeP1 NonzeroProjectiveLine ProjectiveNodeComponents ProjectiveLineSpecialPoints
variable (R : Type) [CommRing R] [IsDomain R] [ValuationRing R]
    {K I : Type} [Field K] [Algebra R K] [IsFractionRing R K] [Finite I] [Nontrivial I]
local notation "φ" => algebraMap R K

variable [Algebra ℂ R]

/-- A proper flat nodal model of the original projective line over the fraction
field with arbitrary distinct ordered finite points and infinity. -/
theorem extend_controlled (ρ : ℂ[X] →+* R) (x : I → K) (hx : Function.Injective x) :
    ∃ (y : I → R) (D : Model ρ y) (u : projectiveLine K ⟶ D.src),
      IsPullback u (lineStructureMorphism K) D.projection (Spec.algebraMap R K) ∧
      (∀ i, labelled x i ≫ u = Spec.algebraMap R K ≫ D.marks i) ∧
      MarkedChain (toBase ℂ R ρ) D.down (points R ρ y) D.marks ∧
      (∃ i j, y i = 0 ∧ y j = 1) := by
  obtain ⟨y, a, b, ha, hy, h, h01⟩ := integral_coordinates R x hx
  obtain ⟨D, hD⟩ := controlled_model_exists ρ y hy
  obtain ⟨v, _, hv, hm⟩ := D.generic (φ) (IsFractionRing.injective R K)
  let σ := (φ).comp ρ
  let e := (lineAffineIso K a b ha).trans (absolute σ).symm
  have he : e.hom ≫ toBase ℂ K σ = lineStructureMorphism K := by
    rw [← absolute_ground, ← Category.assoc]
    have h' : e.hom ≫ (absolute σ).hom = (lineAffineIso K a b ha).hom := by
      rw [show e = _ from rfl, Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.inv_hom_id,
        Category.comp_id]
    rw [h']
    exact lineAffineMorphism_ground K a b ha
  refine ⟨y, D, e.hom ≫ v, ?_, fun i => ?_, hD, h01 inferInstance⟩
  · exact hv.of_iso e.symm (Iso.refl _) (Iso.refl _) (Iso.refl _)
      (by simp) (by
        rw [Iso.refl_hom, Category.comp_id, Iso.symm_hom, ← he, Iso.inv_hom_id_assoc])
      (by simp) (by simp)
  have h' : labelled x i ≫ e.hom = points K σ (φ ∘ y) i := by
    apply (cancel_mono (absolute σ).hom).mp
    rw [absolute_points, Category.assoc]
    change labelled x i ≫ ((lineAffineIso K a b ha).hom ≫ (absolute σ).inv) ≫
      (absolute σ).hom = _
    rw [Category.assoc, Iso.inv_hom_id, Category.comp_id, affine_relabel]
    exact congrArg (fun r => labelled r i) (funext h).symm
  rw [← Category.assoc, h']
  exact hm i

end WP.AlgebraicGeometry.MarkedCurves.SepTree
