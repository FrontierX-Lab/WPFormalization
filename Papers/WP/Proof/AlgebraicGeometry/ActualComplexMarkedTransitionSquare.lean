import Papers.WP.Proof.AlgebraicGeometry.ActualComplexMarkedTransitionPullback

/-! The original comparison of cotangent frames pulls back to the
coefficient of a prescribed marked isomorphism over any test scheme. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.SectionConormal WP.Geometry.SectionConormal.Comparison
open WP.Geometry.SectionConormal.BaseChange WP.Geometry.IntrinsicConormalMatching.Coherence

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale

variable {B C S T U : Scheme.{0}} {g n : ℕ}

variable {F : StableMarkedCurveFamily B g n} {G : StableMarkedCurveFamily C g n}
    {s : S ⟶ B} {t : S ⟶ C} {a : T ⟶ B} {b : T ⟶ C}
    (e : cartesianStableFamily F s ⟶ cartesianStableFamily G t)
    (φ : cartesianStableFamily F a ⟶ cartesianStableFamily G b)

theorem transition_pull (k : Fin n)
    (r : unit B ≅ markedCotangent F k) (u : unit C ≅ markedCotangent G k)
    (w : T ⟶ S) (hw : w ≫ s = a) (hw' : w ≫ t = b)
    (v : (cartesianStableFamily G b).prestable.curve ⟶
      (cartesianStableFamily G t).prestable.curve)
    (h : (cartesianStableFamily G b).prestable.marks k ≫ v =
      w ≫ (cartesianStableFamily G t).prestable.marks k)
    (hl : v ≫ e.iso.inv ≫ pullback.fst F.prestable.projection s =
      φ.iso.inv ≫ pullback.fst F.prestable.projection a)
    (hr : v ≫ pullback.fst G.prestable.projection t =
      pullback.fst G.prestable.projection b) :
    w.appTop (markedCotangentTransition e k r u).val =
      (markedCotangentTransition φ k r u).val := by
  rw [transition_induced, transition_induced]
  apply unit_pull w _ _ _ _ (conormalMap _ _ v w h)
  · rw [induced_action, induced_action]
    exact paste_frame_eq _ _ _ _ _ _ _ _ h r hl hw _
  · simp only [inducedFrame, Iso.trans_hom, asIso_hom]
    unfold stableMarkedCotangent_baseChangeMap
    exact paste_frame_eq _ _ _ _ _ _ _ _ h u hr hw' _

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale
