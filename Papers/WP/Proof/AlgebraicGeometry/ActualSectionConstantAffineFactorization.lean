import Papers.WP.Proof.Geometry.Node.ProjectiveLineGlobalSections
import Mathlib.AlgebraicGeometry.Restrict

/-! A morphism with image in an affine chart of the target is constant on
an original scheme with a section and no nonconstant global functions. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory
open WP.Geometry.GroundSections

namespace WP.AlgebraicGeometry.MarkedCurves

variable {K : Type} [CommRing K] {X Z : Scheme.{0}}
    (q : X ⟶ Spec (CommRingCat.of K)) (x : Spec (CommRingCat.of K) ⟶ X)

private theorem selectedPoint_appTop (hx : x ≫ q = 𝟙 _)
    (hConst : Function.Surjective (constants q)) :
    (q ≫ x).appTop = 𝟙 Γ(X, ⊤) := by
  have h : evaluation x ≫ constants q = 𝟙 Γ(X, ⊤) := by
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro a
    obtain ⟨b, rfl⟩ := hConst a
    change constants q (evaluation x (constants q b)) = constants q b
    exact congrArg (fun k : K => constants q k)
      (ConcreteCategory.congr_hom (constants_evaluation q x hx) b)
  rw [Scheme.Hom.comp_appTop]
  simpa only [WP.Geometry.GroundSections.evaluation, constants, Category.assoc,
    Iso.hom_inv_id_assoc] using h

private theorem affineMap_constant [IsAffine Z] (hx : x ≫ q = 𝟙 _)
    (hConst : Function.Surjective (constants q)) (f : X ⟶ Z) :
    q ≫ x ≫ f = f := by
  have h : ((q ≫ x) ≫ f) ≫ Z.toSpecΓ = f ≫ Z.toSpecΓ := by
    calc
      _ = (q ≫ x) ≫ X.toSpecΓ ≫ Spec.map f.appTop := by
        rw [Category.assoc, Scheme.toSpecΓ_naturality f]
      _ = X.toSpecΓ ≫ Spec.map f.appTop := by
        rw [← Category.assoc, Scheme.toSpecΓ_naturality (q ≫ x),
          selectedPoint_appTop q x hx hConst, Spec.map_id, Category.comp_id]
      _ = _ := (Scheme.toSpecΓ_naturality f).symm
  exact (Category.assoc q x f).symm.trans ((cancel_mono Z.toSpecΓ).mp h)

/-- If an entire original scheme lands in one affine target chart, the map
factors uniquely through its original coefficient scheme. -/
theorem existsUnique_actualConstantMap_of_affineChart
    (hx : x ≫ q = 𝟙 _) (hConst : Function.Surjective (constants q))
    (f : X ⟶ Z) (W : Z.affineOpens) (hW : Set.range f ⊆ (W.val : Set Z)) :
    ∃! t : Spec (CommRingCat.of K) ⟶ Z, q ≫ t = f := by
  let j := W.val.ι
  let : IsAffine W.val.toScheme := W.property
  have hRange : Set.range f ⊆ Set.range j :=
    fun z hz => ⟨⟨z, hW hz⟩, rfl⟩
  let f' := IsOpenImmersion.lift j f hRange
  have hf' : f' ≫ j = f := IsOpenImmersion.lift_fac _ _ _
  have hf : q ≫ x ≫ f = f := by
    calc
      q ≫ x ≫ f = q ≫ x ≫ f' ≫ j := congrArg (fun a => q ≫ x ≫ a) hf'.symm
      _ = (q ≫ x ≫ f') ≫ j := by simp only [Category.assoc]
      _ = f' ≫ j := congrArg (· ≫ j) (affineMap_constant q x hx hConst f')
      _ = f := hf'
  refine ⟨x ≫ f, hf, fun t ht => ?_⟩
  calc
    t = x ≫ q ≫ t := by rw [← Category.assoc, hx, Category.id_comp]
    _ = x ≫ f := congrArg (x ≫ ·) ht

end WP.AlgebraicGeometry.MarkedCurves
