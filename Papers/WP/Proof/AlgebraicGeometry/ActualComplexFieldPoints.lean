import Papers.WP.Proof.AlgebraicGeometry.ActualComplexFiniteComparisonLimits

/-! Affine point coordinates for changes of the test ring. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter Topology

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Ultra

local notation:max "pt " R:max => Spec (CommRingCat.of R)
variable {R S : Type} [CommRing R] [CommRing S] {W X : Scheme.{0}}


def read (x : pt R ⟶ W) : Γ(W, ⊤) →+* R :=
  (x.appTop ≫ (Scheme.ΓSpecIso (CommRingCat.of R)).hom).hom

theorem read_comp (f : W ⟶ X) (x : pt R ⟶ W) :
    read (x ≫ f) = (read x).comp f.appTop.hom := by
  unfold read
  rw [Scheme.Hom.comp_appTop, Category.assoc]
  rfl

theorem toSpec (x : pt R ⟶ W) :
    x ≫ W.toSpecΓ = Spec.map (CommRingCat.ofHom (read x)) := by
  change x ≫ W.toSpecΓ = Spec.map (x.appTop ≫ (Scheme.ΓSpecIso _).hom)
  rw [Scheme.toSpecΓ_naturality, Spec.map_comp, SpecMap_ΓSpecIso_hom]

theorem read_injective [IsAffine W] : Function.Injective (read (W := W) (R := R)) := by
  intro x y h
  apply (cancel_mono W.toSpecΓ).mp
  rw [toSpec, toSpec, h]

def write [IsAffine W] (u : Γ(W, ⊤) →+* R) : pt R ⟶ W :=
  Spec.map (CommRingCat.ofHom u) ≫ W.isoSpec.inv

theorem read_write [IsAffine W] (u : Γ(W, ⊤) →+* R) : read (write u) = u := by
  have h := toSpec (write u)
  rw [write, Category.assoc, ← Scheme.isoSpec_hom, Iso.inv_hom_id, Category.comp_id] at h
  exact congrArg CommRingCat.Hom.hom (Spec.map_injective h.symm)

theorem read_map (x : pt R ⟶ W) (u : R →+* S) :
    read (Spec.map (CommRingCat.ofHom u) ≫ x) = u.comp (read x) := by
  have h := toSpec (Spec.map (CommRingCat.ofHom u) ≫ x)
  rw [Category.assoc, toSpec, ← Spec.map_comp, ← CommRingCat.ofHom_comp] at h
  exact congrArg CommRingCat.Hom.hom (Spec.map_injective h.symm)

theorem over_iff (p : W ⟶ pt ℂ) (x : pt R ⟶ W) (u : ℂ →+* R) :
    x ≫ p = Spec.map (CommRingCat.ofHom u) ↔ (read x).comp (complexGroundScalar p) = u := by
  have h : (read x).comp (complexGroundScalar p) =
      (((Scheme.ΓSpecIso _).inv ≫ (x ≫ p).appTop) ≫ (Scheme.ΓSpecIso _).hom).hom := by
    rw [Scheme.Hom.comp_appTop, ← Category.assoc]
    rfl
  rw [h]
  let f := (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv
  have e : Spec.map ((f ≫ (x ≫ p).appTop) ≫ (Scheme.ΓSpecIso _).hom) = x ≫ p := by
    rw [Category.assoc, Spec.map_comp]
    change Spec.map (CommRingCat.ofHom (read (x ≫ p))) ≫ Spec.map f = _
    rw [← toSpec, Category.assoc, ← SpecMap_ΓSpecIso_hom, ← Spec.map_comp]
    simp [f]
  constructor
  · intro hx
    exact congrArg CommRingCat.Hom.hom (Spec.map_injective (e.trans hx))
  · intro hx
    exact e.symm.trans (congrArg (fun v : ℂ →+* R => Spec.map (CommRingCat.ofHom v)) hx)


end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Ultra
