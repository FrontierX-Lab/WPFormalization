import Papers.WP.Proof.AlgebraicGeometry.ActualClopenCompactAffineLimitDescent
import Papers.WP.Proof.AlgebraicGeometry.ActualBaseChangedAffineTransitionLimit
import Mathlib.AlgebraicGeometry.Morphisms.Proper

/-! A compact open in a separated, quasi-compact, universally closed
ambient scheme becomes universally closed at a finite stage when it
is universally closed over the limit. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

namespace WP.AlgebraicGeometry.MarkedCurves

variable {I : Type} [Category.{0} I] [IsCofiltered I] {S Z : Scheme.{0}}
  (D : I ⥤ Scheme.{0}) (t : D ⟶ (Functor.const I).obj S)
  (c : Cone D) (q : c.pt ⟶ S) (hq : ∀ i, c.π.app i ≫ t.app i = q)
  (p : Z ⟶ S) [QuasiCompact p] [IsSeparated p] [UniversallyClosed p] (W : Z.Opens)

include hq

/-- A compact open of a universally closed ambient scheme is universally
closed after a finite-stage change of coefficients if it is universally
closed over the actual limit. -/
theorem exists_actualFiniteStageUniversallyClosedOpen
    [∀ {i j : I} (u : i ⟶ j), IsAffineHom (D.map u)]
    [∀ i : I, CompactSpace ↥(D.obj i)] [∀ i : I, QuasiSeparatedSpace ↥(D.obj i)]
    [∀ i, QuasiCompact (t.app i)] [CompactSpace ↥c.pt] (hc : IsLimit c) (hW : IsCompact (W : Set Z))
    [UniversallyClosed ((pullback.snd q p ⁻¹ᵁ W).ι ≫ pullback.fst q p)] :
    ∃ i : I, UniversallyClosed ((pullback.snd (t.app i) p ⁻¹ᵁ W).ι ≫ pullback.fst (t.app i) p) := by
  let A := actualBaseChangedAffineTransitionDiagram D t p
  let L := actualBaseChangedAffineTransitionCone D t p c q hq
  let Lc := actualBaseChangedAffineTransitionCone_isLimit D t p c q hq hc
  let V : L.pt.Opens := pullback.snd q p ⁻¹ᵁ W
  let V' (i : I) : (A.obj i).Opens := pullback.snd (t.app i) p ⁻¹ᵁ W
  have _ : UniversallyClosed V.ι :=
    UniversallyClosed.of_comp_of_isSeparated V.ι (pullback.fst q p)
  have hV : IsClosed (V : Set L.pt) := by
    simpa only [Set.image_univ, Scheme.Opens.range_ι] using
      V.ι.isClosedMap (Set.univ : Set V.toScheme) isClosed_univ
  have _ : CompactSpace ↥L.pt := QuasiCompact.compactSpace_of_compactSpace (pullback.fst q p)
  have _ (i : I) : CompactSpace ↥(A.obj i) :=
    QuasiCompact.compactSpace_of_compactSpace (pullback.fst (t.app i) p)
  have _ (i : I) : QuasiSeparatedSpace ↥(A.obj i) :=
    quasiSeparatedSpace_of_quasiSeparated (pullback.fst (t.app i) p)
  have _ {i j : I} (u : i ⟶ j) : IsAffineHom (A.map u) :=
    inferInstanceAs (IsAffineHom ((actualBaseChangedAffineTransitionDiagram D t p).map u))
  let i₀ : I := Classical.choice IsCofiltered.nonempty
  have hV' : L.π.app i₀ ⁻¹ᵁ V' i₀ = V := by
    change L.π.app i₀ ⁻¹ᵁ (pullback.snd (t.app i₀) p ⁻¹ᵁ W) =
      pullback.snd q p ⁻¹ᵁ W
    rw [← Scheme.Hom.comp_preimage, show L.π.app i₀ ≫ pullback.snd (t.app i₀) p =
      pullback.snd q p from pullback.lift_snd _ _ _]
  have hCompact : IsCompact (V' i₀ : Set (A.obj i₀)) :=
    QuasiCompact.isCompact_preimage (f := pullback.snd (t.app i₀) p) _ W.isOpen hW
  obtain ⟨i, u, hu⟩ := exists_actualClopen_compactMapPreimage_at_finiteStage A L Lc i₀ (V' i₀)
    hCompact (hV' ▸ hV)
  have h : A.map u ⁻¹ᵁ V' i₀ = V' i := by
    change A.map u ⁻¹ᵁ (pullback.snd (t.app i₀) p ⁻¹ᵁ W) =
      pullback.snd (t.app i) p ⁻¹ᵁ W
    rw [← Scheme.Hom.comp_preimage, show A.map u ≫ pullback.snd (t.app i₀) p =
      pullback.snd (t.app i) p from pullback.lift_snd _ _ _]
  have _ : IsClosedImmersion (V' i).ι := IsClosedImmersion.of_isPreimmersion _ (by
    rw [Scheme.Opens.range_ι]
    exact h ▸ hu)
  exact ⟨i, inferInstanceAs (UniversallyClosed ((V' i).ι ≫ pullback.fst (t.app i) p))⟩

end WP.AlgebraicGeometry.MarkedCurves
