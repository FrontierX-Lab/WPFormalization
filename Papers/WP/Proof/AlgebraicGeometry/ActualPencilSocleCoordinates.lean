import Papers.WP.Proof.AlgebraicGeometry.ActualPencilSocleCorrection

/-! The two actual affine opens of the pencil and their reciprocal coordinates
lift simultaneously, preserving both prescribed basic-open equations. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open WP.AlgebraicGeometry.MarkedCurves.SocleCover
open WP.AlgebraicGeometry.MarkedCurves.FourChart.LocalNode

namespace WP.AlgebraicGeometry.MarkedCurves.PencilLift

variable {X Z : Scheme.{0}} {A : Type} [CommRing A]

/-- An ordered affine cover, with the two coordinates of the map to the line. -/
structure Coordinates (X : Scheme.{0}) where
  U : X.Opens
  V : X.Opens
  g : Γ(X, U)
  f : Γ(X, V)
  affineU : IsAffineOpen U
  affineV : IsAffineOpen V
  cover : U ⊔ V = ⊤
  basicU : X.basicOpen g = U ⊓ V
  basicV : X.basicOpen f = V ⊓ U
  reciprocal : left U V g * right U V f = 1

/-- The original affine chart coordinates are recovered on the nose. -/
structure Lifts (i : Z ⟶ X) (P : Coordinates Z) (Q : Coordinates X) : Prop where
  opensU : i ⁻¹ᵁ Q.U = P.U
  opensV : i ⁻¹ᵁ Q.V = P.V
  coordU : i.appLE Q.U P.U opensU.ge Q.g = P.g
  coordV : i.appLE Q.V P.V opensV.ge Q.f = P.f

private theorem preimage_inj (i : Z ⟶ X) [Surjective i] {U V : X.Opens}
    (h : i ⁻¹ᵁ U = i ⁻¹ᵁ V) : U = V :=
  SetLike.coe_injective (Set.preimage_injective.mpr i.surjective
    (congrArg (fun T : Z.Opens => (T : Set Z)) h))

private theorem lift_open (i : Z ⟶ X) [IsClosedImmersion i] (U : Z.Opens) :
    ∃ W : X.Opens, i ⁻¹ᵁ W = U := by
  obtain ⟨W, hW, h⟩ := i.isClosedEmbedding.isEmbedding.isInducing.isOpen_iff.mp U.isOpen
  exact ⟨⟨W, hW⟩, SetLike.coe_injective h⟩

variable [IsLocalRing A] {e : A} (he : e ≠ 0) (hs : e * e = 0)
    (hm : ∀ m ∈ IsLocalRing.maximalIdeal A, m * e = 0)
    {q : X ⟶ Spec (CommRingCat.of A)} [Flat q] [LocallyOfFiniteType q] [IsSeparated q]
    {i : Z ⟶ X} {r : Z ⟶ Spec (CommRingCat.of (A ⧸ Ideal.span {e}))}
    (h : IsPullback i r q (cut e))

include he hs hm h in
/-- Solvability of the linear overlap equation on the quotient curve implies
the existence of an actual lifted pencil on the whole flat family. -/
theorem exists_lift (P : Coordinates Z) (hL : Solvable P.g P.f) :
    ∃ Q : Coordinates X, Lifts i P Q := by
  let _ : X.IsSeparated := ⟨by rw [← terminal.comp_from q]; infer_instance⟩
  let _ : IsClosedImmersion i := MorphismProperty.of_isPullback h.flip (cut_closed e)
  let _ : Surjective i :=
    MorphismProperty.of_isPullback h.flip (show Surjective (cut e) from ⟨onto_cut hs⟩)
  obtain ⟨U, V, g, f, hu, hv, hc, hg, hf, hr⟩ := P
  obtain ⟨W, rfl⟩ := lift_open i U
  obtain ⟨T, rfl⟩ := lift_open i V
  have hW := affine_open_thickening he hs hm h hu
  have hT := affine_open_thickening he hs hm h hv
  obtain ⟨G, F, hG, hF, hGF⟩ := lift_reciprocal h hs hW hT g f hr hL
  have hc' : W ⊔ T = ⊤ := by
    apply preimage_inj i
    rw [i.preimage_sup, i.preimage_top, hc]
  have hg' : X.basicOpen G = W ⊓ T := by
    apply preimage_inj i
    rw [Scheme.preimage_basicOpen, hG, hg, i.preimage_inf]
  have hf' : X.basicOpen F = T ⊓ W := by
    apply preimage_inj i
    rw [Scheme.preimage_basicOpen, hF, hf, i.preimage_inf]
  refine ⟨⟨W, T, G, F, hW, hT, hc', hg', hf', hGF⟩, rfl, rfl, ?_, ?_⟩
  · change i.appLE W _ le_rfl G = g
    rw [i.appLE_eq_app, hG]
  · change i.appLE T _ le_rfl F = f
    rw [i.appLE_eq_app, hF]

end WP.AlgebraicGeometry.MarkedCurves.PencilLift
