import Papers.WP.Proof.AlgebraicGeometry.ActualPencilJetLinearity

/-! Linearity of all velocity coordinates extracted from one simultaneous frame. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Module
open WP.Geometry.Prestable
open scoped TensorProduct

namespace WP.AlgebraicGeometry.MarkedCurves.PencilLift.Comparison

open PencilGrad Variation


open WP.AlgebraicGeometry.CurveGenus TrivSqZeroExt
open scoped DualNumber

variable {X Y Z : Scheme.{0}} {q : X ⟶ Spec (CommRingCat.of ℂ)}
    {p : Y ⟶ Spec (CommRingCat.of ℂ[ε])} {t : Z ⟶ Spec (CommRingCat.of Two)}
    {j : Y ⟶ X} {k : Z ⟶ X}
    (H : IsPullback j p q (Spec.algebraMap ℂ ℂ[ε]))
    (G : IsPullback k t q (Spec.algebraMap ℂ Two))
    {U : X.Opens} (hU : IsAffineOpen U)

theorem linear_frame [X.IsSeparated] {m g : ℕ} {P : Coordinates X}
    (B : AffineFrame q P (weight m g) none) (W : Frames t m g)
    (v : Direction → space B) {i : X ⟶ Z} [Surjective i]
    (he : i ≫ k = 𝟙 X) (hw : Reduces i B W.2)
    (h : ∀ L, Reduces (along H G L) (realize H B (v L)).2 W.2) (L N : Direction) (c : ℂ) :
    letI : Algebra ℂ Γ(X, P.U) := (affineGroundConstants q P.U).hom.toAlgebra
    letI : Algebra ℂ Γ(X, P.V) := (affineGroundConstants q P.V).hom.toAlgebra
    v (L + c • N) = v L + c • v N := by
  let _ : Algebra ℂ Γ(X, P.U) := (affineGroundConstants q P.U).hom.toAlgebra
  let _ : Algebra ℂ Γ(X, P.V) := (affineGroundConstants q P.V).hom.toAlgebra
  obtain ⟨hW, _, _⟩ := hw
  apply Subtype.ext
  refine Prod.ext (Prod.ext ?_ ?_) (funext fun r => Prod.ext ?_ ?_)
  · refine jet_linear H G P.affineU P.g (fun l => (v l).val.1.1) W.1.g he hW.opensU ?_ L N c
    intro l
    obtain ⟨h', _, _⟩ := h l
    exact ⟨h'.opensU.ge, h'.coordU⟩
  · refine jet_linear H G P.affineV P.f (fun l => (v l).val.1.2) W.1.f he hW.opensV ?_ L N c
    intro l
    obtain ⟨h', _, _⟩ := h l
    exact ⟨h'.opensV.ge, h'.coordV⟩
  · refine jet_linear H G P.affineU (B.x (some r)) (fun l => ((v l).val.2 r).1)
      (W.2.x (some r)) he hW.opensU ?_ L N c
    intro l
    obtain ⟨h', hx, _⟩ := h l
    exact ⟨h'.opensU.ge, hx (some r)⟩
  · refine jet_linear H G P.affineV (B.y (some r)) (fun l => ((v l).val.2 r).2)
      (W.2.y (some r)) he hW.opensV ?_ L N c
    intro l
    obtain ⟨h', _, hy⟩ := h l
    exact ⟨h'.opensV.ge, hy (some r)⟩

end WP.AlgebraicGeometry.MarkedCurves.PencilLift.Comparison
