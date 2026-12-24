import Papers.WP.Proof.AlgebraicGeometry.ActualPencilAffineBaseChange
import Papers.WP.Proof.AlgebraicGeometry.ActualPencilSocleDifference

/-! Framed pencils with the positive overlap condition form an iterated lifting
problem. Along a composite, both lists of primitive sections reduce to the
original list, and the obstruction condition is preserved at every step. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.AlgebraicGeometry.MarkedCurves.FourChart.LocalNode

namespace WP.AlgebraicGeometry.MarkedCurves.PencilLift

variable {X Y Z : Scheme.{0}} {A D K ι : Type} [CommRing A] [CommRing D] [CommRing K]
    {q : X ⟶ Spec (CommRingCat.of A)} {p : Y ⟶ Spec (CommRingCat.of D)}
    {r : Z ⟶ Spec (CommRingCat.of K)} {P : Coordinates Z} {R : Coordinates Y}
    {Q : Coordinates X} {d : ι → ℕ} {o : ι}

private theorem app_comp {i : Z ⟶ Y} {j : Y ⟶ X} {U : X.Opens} {V : Y.Opens}
    {W : Z.Opens} (h : j ⁻¹ᵁ U = V) (k : i ⁻¹ᵁ V = W)
    {x : Γ(X, U)} {y : Γ(Y, V)} {z : Γ(Z, W)}
    (hx : j.appLE U V h.ge x = y) (hy : i.appLE V W k.ge y = z) :
    (i ≫ j).appLE U W (k.ge.trans (i.preimage_mono h.ge)) x = z := by
  rw [← Scheme.Hom.appLE_comp_appLE i j U V W h.ge k.ge,
    ConcreteCategory.comp_apply, hx, hy]

/-- Simultaneous reduction of both coordinates and each primitive basis vector. -/
def Reduces (i : Z ⟶ X) (B : AffineFrame r P d o) (E : AffineFrame q Q d o) : Prop :=
  ∃ h : Lifts i P Q,
    (∀ j, i.appLE Q.U P.U h.opensU.ge (E.x j) = B.x j) ∧
    (∀ j, i.appLE Q.V P.V h.opensV.ge (E.y j) = B.y j)

theorem Reduces.comp {i : Z ⟶ Y} {j : Y ⟶ X} {B : AffineFrame r P d o}
    {F : AffineFrame p R d o} {E : AffineFrame q Q d o}
    (h : Reduces i B F) (k : Reduces j F E) : Reduces (i ≫ j) B E := by
  obtain ⟨hi, hx, hy⟩ := h
  obtain ⟨hj, hu, hv⟩ := k
  exact ⟨⟨by rw [Scheme.Hom.comp_preimage, hj.opensU, hi.opensU],
    by rw [Scheme.Hom.comp_preimage, hj.opensV, hi.opensV],
    app_comp hj.opensU hi.opensU hj.coordU hi.coordU,
    app_comp hj.opensV hi.opensV hj.coordV hi.coordV⟩,
    fun t => app_comp hj.opensU hi.opensU (hu t) (hx t),
    fun t => app_comp hj.opensV hi.opensV (hv t) (hy t)⟩

/-- The positive overlap condition, the affine generators and the chart
functions lift simultaneously across a small extension. -/
theorem lift_step [IsLocalRing A] [Flat q] [LocallyOfFiniteType q] [IsSeparated q]
    {e : A} (he : e ≠ 0) (hsq : e * e = 0)
    (hm : ∀ m ∈ IsLocalRing.maximalIdeal A, m * e = 0)
    {i : Z ⟶ X} {s : Z ⟶ Spec (CommRingCat.of (A ⧸ Ideal.span {e}))}
    (h : IsPullback i s q (cut e)) (hd : d o = 0) (h₀ : ∀ j, d j = 0 → j = o)
    (B : AffineFrame s P d o) (hD : Difference P.g P.V 1) :
    ∃ (T : Coordinates X) (E : AffineFrame q T d o), Reduces i B E ∧ Difference T.g T.V 1 := by
  let _ : X.IsSeparated := ⟨by rw [← terminal.comp_from q]; infer_instance⟩
  have hL := (hD.positive P.reciprocal 2 (by decide)).tangent P.reciprocal
  obtain ⟨T, hl⟩ := exists_lift he hsq hm h P hL
  obtain ⟨E, hx, hy⟩ := lift_affine_frame hsq h hl hD hd h₀ B
  exact ⟨T, E, ⟨hl, hx, hy⟩, lift_difference hsq h hl hD⟩

end WP.AlgebraicGeometry.MarkedCurves.PencilLift
