import Papers.WP.Proof.AlgebraicGeometry.ActualPencilAffinePoint
import Papers.WP.Proof.AlgebraicGeometry.ActualPencilFrameLifts

/-! Reduction of a framed pencil induces coefficientwise reduction of its
multiplication table and of the actual parameter point. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.AlgebraicGeometry.CurveGenus WP.AlgebraicGeometry.MarkedCurves.PencilGrad

namespace WP.AlgebraicGeometry.MarkedCurves.PencilLift

variable {X Z : Scheme.{0}} {A D ι : Type} [CommRing A] [CommRing D]
    {q : X ⟶ Spec (CommRingCat.of A)} {r : Z ⟶ Spec (CommRingCat.of D)} {i : Z ⟶ X}

theorem pull_scalar (ρ : A →+* D) (h : i ≫ q = r ≫ Spec.map (CommRingCat.ofHom ρ))
    {U : X.Opens} {V : Z.Opens} (l : V ≤ i ⁻¹ᵁ U) :
    affineGroundConstants q U ≫ i.appLE U V l =
      CommRingCat.ofHom ρ ≫ affineGroundConstants r V := by
  let f := Spec.map (CommRingCat.ofHom ρ)
  have hi : f.appLE ⊤ ⊤ (by simp) = f.appTop := f.appLE_eq_app
  have hs : (Scheme.ΓSpecIso (CommRingCat.of A)).inv ≫ f.appTop =
      CommRingCat.ofHom ρ ≫ (Scheme.ΓSpecIso (CommRingCat.of D)).inv := by
    apply (cancel_mono (Scheme.ΓSpecIso (CommRingCat.of D)).hom).mp
    unfold f
    rw [Category.assoc, Scheme.ΓSpecIso_naturality, Iso.inv_hom_id_assoc, Category.assoc,
      Iso.inv_hom_id, Category.comp_id]
  have he (p p' : Z ⟶ Spec (CommRingCat.of A)) (e : p = p') :
      p.appLE ⊤ V (by simp) = p'.appLE ⊤ V (by simp) := by subst p'; rfl
  rw [affineGroundConstants, affineGroundConstants, Category.assoc, Scheme.Hom.appLE_comp_appLE,
    ← Category.assoc (CommRingCat.ofHom ρ), ← hs, ← hi, Category.assoc,
    Scheme.Hom.appLE_comp_appLE]
  exact congrArg (fun a => (Scheme.ΓSpecIso (CommRingCat.of A)).inv ≫ a) (he _ _ h)

variable {P : Coordinates Z} {Q : Coordinates X} {d : ι → ℕ} {o : ι}
    {B : AffineFrame r P d o} {E : AffineFrame q Q d o}

theorem AffineFrame.reduces_baseChange (E : AffineFrame q Q d o)
    {f : Spec (CommRingCat.of D) ⟶ Spec (CommRingCat.of A)} (h : IsPullback i r q f) :
    Reduces i (E.baseChange h) E := by
  have he (U : X.Opens) (x : Γ(X, U)) : i.appLE U _ le_rfl x = i.app U x :=
    ConcreteCategory.congr_hom i.appLE_eq_app x
  exact ⟨⟨rfl, rfl, he _ _, he _ _⟩, fun _ => he _ _, fun _ => he _ _⟩

theorem Reduces.table [Finite ι] (h : Reduces i B E) (ρ : A →+* D)
    (he : i ≫ q = r ≫ Spec.map (CommRingCat.ofHom ρ)) :
    ρ ∘ E.table = B.table := by
  let _ := Fintype.ofFinite ι
  obtain ⟨l, _, hy⟩ := h
  apply B.unique
  intro j k
  have hs (x : A) : i.appLE Q.V P.V l.opensV.ge (affineGroundConstants q Q.V x) =
      affineGroundConstants r P.V (ρ x) :=
    ConcreteCategory.congr_hom (pull_scalar ρ he l.opensV.ge) x
  have hw := congrArg (i.appLE Q.V P.V l.opensV.ge) (E.productsV j k)
  simp only [map_sum, map_mul, map_pow, hs, l.coordV, hy] at hw
  exact hw

variable [Fintype ι] [DecidableEq ι] [Algebra ℂ A] [Algebra ℂ D]

theorem Reduces.point (h : Reduces i B E) (ρ : A →ₐ[ℂ] D)
    (he : i ≫ q = r ≫ Spec.map (CommRingCat.ofHom ρ.toRingHom)) (hd : d o = 0) :
    ρ.comp (E.point hd) = B.point hd := by
  apply Table.unique
  intro p
  rw [AlgHom.comp_apply, AffineFrame.point_apply, AffineFrame.point_apply]
  exact congrFun (h.table ρ.toRingHom he) p

end WP.AlgebraicGeometry.MarkedCurves.PencilLift
