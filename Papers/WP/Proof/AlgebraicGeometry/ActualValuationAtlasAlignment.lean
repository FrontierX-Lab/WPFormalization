import Papers.WP.Proof.AlgebraicGeometry.ActualValuationAtlasDerivative
import Papers.WP.Proof.AlgebraicGeometry.ActualCanonicalModuleAtlasBaseChange

/-! Genuine derivative sections under change of frames, and the adjoint
of the actual atlas comparison along a change of ground ring. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace KaehlerDifferential TensorProduct
open scoped TensorProduct
open WP.AlgebraicGeometry.ActualRelativeAffineCanonicalLine

namespace WP.AlgebraicGeometry.MarkedCurves

variable {R S : Type} [CommRing R] [CommRing S] {X Y : Scheme.{0}} [X.IsSeparated] [Y.IsSeparated]
  {p : X ⟶ Spec (CommRingCat.of R)} {q : Y ⟶ Spec (CommRingCat.of S)}
  (F : ∀ x : X, ActualRelativeCanonicalModuleFrame p x)

omit [X.IsSeparated] in
private theorem coversAtlas : ⨆ x : X, (F x).originalOpen = ⊤ := by
  apply eq_top_iff.mpr
  intro x _
  exact Opens.mem_iSup.mpr ⟨x, (F x).originalOpen_mem⟩

set_option maxHeartbeats 1200000 in
-- Read both derivatives in the second chart and apply the true transition formula.
/-- The canonical isomorphism changing the chart choice preserves the
actual fundamental differential of each affine coordinate. -/
theorem actualValuationAtlasDerivative_choice
    (H : ∀ x : X, ActualRelativeCanonicalModuleFrame p x)
    {U : X.Opens} {x y : X} (hU : IsAffineOpen U) (hx : U ≤ (F x).originalOpen)
    (hy : U ≤ (H y).originalOpen) (a : Γ(X,U)) :
    (actualCanonicalModuleAtlasLine_choiceIso F H).hom.val.app (op U)
      (actualValuationAtlasDerivative F hU hx a) =
      actualValuationAtlasDerivative H hU hy a := by
  let v := actualValuationAtlasDerivative F hU hx a
  let E := actualCanonicalModulePairFrames F H
  apply (actualCanonicalModuleAtlasLine_sectionFrame H hy).injective
  refine (actualCanonicalModuleIndexedLine_choiceIso_sectionFrame F H
    (coversAtlas F) (coversAtlas H) hx hy v).trans ?_
  refine (congrArg (fun a : Γ(X,U) => a * actualCanonicalModuleIndexedLine_sectionFrame F hx v)
    (actualCanonicalModuleIndexedTransition_restrict E (Sum.inr y) (Sum.inl x)
      hU (le_inf hy hx))).trans ?_
  change ((F x).transition (H y) hU hx hy).val *
    actualCanonicalModuleAtlasLine_sectionFrame F hx
      (actualValuationAtlasDerivative F hU hx a) = _
  rw [actualValuationAtlasDerivative_coefficient F hU hx,
    actualValuationAtlasDerivative_coefficient H hU hy]
  exact ((F x).overlapDifferentialCoefficient_change (H y) hU hx hy a).symm

private abbrev O (x : X) := (F x).originalOpen
private abbrev res {U V : X.Opens} (h : V ≤ U) := X.presheaf.map (homOfLE h).op
private abbrev u := actualCanonicalModuleIndexedTransition F

private theorem diag (i : X) :
    res (show O F i ≤ O F i ⊓ O F i from le_inf le_rfl le_rfl) (u F i i) = 1 := by
  unfold u
  rw [actualCanonicalModuleIndexedTransition_restrict F i i (F i).originalOpen_isAffine,
    (F i).transition_refl (F i).originalOpen_isAffine le_rfl]
  rfl

private theorem cocycle (i j k : X) :
    let W := O F i ⊓ (O F j ⊓ O F k)
    res (show W ≤ O F i ⊓ O F j from le_inf inf_le_left (inf_le_right.trans inf_le_left))
        (u F i j) *
      res (show W ≤ O F j ⊓ O F k from inf_le_right) (u F j k) =
    res (show W ≤ O F i ⊓ O F k from le_inf inf_le_left (inf_le_right.trans inf_le_right))
        (u F i k) := by
  intro W
  let hW : IsAffineOpen W := (F i).originalOpen_isAffine.inf
    ((F j).originalOpen_isAffine.inf (F k).originalOpen_isAffine)
  let hi : W ≤ O F i := inf_le_left
  let hj : W ≤ O F j := inf_le_right.trans inf_le_left
  let hk : W ≤ O F k := inf_le_right.trans inf_le_right
  unfold u
  rw [actualCanonicalModuleIndexedTransition_restrict F i j hW,
    actualCanonicalModuleIndexedTransition_restrict F j k hW,
    actualCanonicalModuleIndexedTransition_restrict F i k hW,mul_comm]
  exact congrArg Units.val ((F k).transition_trans (F j) (F i) hW hk hj hi)

variable (f : Y ⟶ X) (G : ∀ y : Y, ActualRelativeCanonicalModuleFrame q y)
  (h : ∀ y, f ⁻¹ᵁ O F (f y) = O G y)

private abbrev uv (y z : Y) :=
  actualZariskiGluedLine_restrictTransition (O F) (u F) f (f y) (f z)

set_option maxHeartbeats 1800000 in
-- Trace the original adjoint through the selected subcover and the aligned transport.
/-- The pullback comparison on aligned charts reads exactly the pulled
coefficient, including when the two ground rings differ. -/
theorem actualValuationAtlas_aligned_adj
    (H : ∀ y z : Y, res (inf_le_inf (h y).ge (h z).ge) (uv F f y z) = u G y z)
    {W : X.Opens} {y : Y} (hw : W ≤ O F (f y)) (v : Γ(actualCanonicalModuleAtlasLine F,W)) :
    actualCanonicalModuleAtlasLine_sectionFrame G ((f.preimage_mono hw).trans (h y).le)
      ((((Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv _ _)
        (actualCanonicalModuleAtlasLine_pullback_of_frames F f G h H).hom).val.app (op W) v) =
        f.app W (actualCanonicalModuleAtlasLine_sectionFrame F hw v) := by
  have hc : (⨆ y, f ⁻¹ᵁ O F (f y)) = ⊤ := by
    simp_rw [h]
    exact coversAtlas G
  let A := actualCanonicalModuleIndexedLine_pullback_subcoverIso F f (coversAtlas F) f hc
  let B := actualZariskiGluedLine_congr (fun y : Y => f ⁻¹ᵁ O F (f y)) (uv F f) (u G) h H
  let adj := Scheme.Modules.pullbackPushforwardAdjunction f
  change actualCanonicalModuleAtlasLine_sectionFrame G ((f.preimage_mono hw).trans (h y).le)
    ((adj.homEquiv _ _ (A.hom ≫ B.hom)).val.app (op W) v) = _
  rw [Adjunction.homEquiv_naturality_right]
  let s := (adj.homEquiv _ _ A.hom).val.app (op W) v
  refine Eq.trans ?_ (actualCanonicalModuleIndexedLine_pullback_subcoverAdjoint_sectionFrame
    F f (coversAtlas F) f hc hw v)
  exact actualZariskiGluedLine_congr_sectionFrame _ (uv F f)
    (fun y => actualZariskiGluedLine_pullbackTransition_diag (O F) (u F) (diag F) f (f y))
    (fun y z w => actualZariskiGluedLine_pullbackTransition_cocycle (O F)
      (u F) (cocycle F) f (f y) (f z) (f w)) (u G) h H (diag G) (cocycle G)
      (f.preimage_mono hw) s

end WP.AlgebraicGeometry.MarkedCurves
