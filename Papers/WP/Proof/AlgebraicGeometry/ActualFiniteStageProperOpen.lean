import Papers.WP.Proof.AlgebraicGeometry.ActualClopenAffineLimitDescent
import Papers.WP.Proof.AlgebraicGeometry.ActualBaseChangedAffineTransitionLimit
import Mathlib.AlgebraicGeometry.Morphisms.Proper

/-! If an actual finite-stage model has an open immersion into a
proper scheme, properness on the original base makes that open closed
after a finite coefficient refinement. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

namespace WP.AlgebraicGeometry.MarkedCurves

variable {I : Type} [Category.{0} I] [IsCofiltered I] {S Z : Scheme.{0}}
  (D : I ⥤ Scheme.{0}) (t : D ⟶ (Functor.const I).obj S)
  (c : Cone D) (q : c.pt ⟶ S) (hq : ∀ i, c.π.app i ≫ t.app i = q)
  (p : Z ⟶ S) [IsProper p] (W : Z.Opens)

include hq

/-- An open of a proper model which becomes proper over the actual limit
is already proper after one finite-stage change of coefficients. -/
theorem exists_actualFiniteStageProperOpen
    [∀ {i j : I} (u : i ⟶ j), IsAffineHom (D.map u)]
    [∀ i : I, IsNoetherian (D.obj i)] [CompactSpace ↥c.pt] (hc : IsLimit c)
    [IsProper ((pullback.snd q p ⁻¹ᵁ W).ι ≫ pullback.fst q p)] :
    ∃ i : I, IsProper ((pullback.snd (t.app i) p ⁻¹ᵁ W).ι ≫ pullback.fst (t.app i) p) := by
  let A := actualBaseChangedAffineTransitionDiagram D t p
  let L := actualBaseChangedAffineTransitionCone D t p c q hq
  let Lc := actualBaseChangedAffineTransitionCone_isLimit D t p c q hq hc
  let V : L.pt.Opens := pullback.snd q p ⁻¹ᵁ W
  let V' (i : I) : (A.obj i).Opens := pullback.snd (t.app i) p ⁻¹ᵁ W
  have _ : IsProper V.ι := IsProper.of_comp V.ι (pullback.fst q p)
  have hV : IsClosed (V : Set L.pt) := by
    simpa only [Set.image_univ, Scheme.Opens.range_ι] using
      V.ι.isClosedMap (Set.univ : Set V.toScheme) isClosed_univ
  have _ : CompactSpace ↥L.pt := QuasiCompact.compactSpace_of_compactSpace (pullback.fst q p)
  have _ (i : I) : NoetherianSpace ↥(A.obj i) := by
    have _ : CompactSpace ↥(pullback (t.app i) p) :=
      QuasiCompact.compactSpace_of_compactSpace (pullback.fst (t.app i) p)
    have _ : IsNoetherian (pullback (t.app i) p) := {}
    exact inferInstanceAs (NoetherianSpace ↥(pullback (t.app i) p))
  have _ {i j : I} (u : i ⟶ j) : IsAffineHom (A.map u) :=
    inferInstanceAs (IsAffineHom ((actualBaseChangedAffineTransitionDiagram D t p).map u))
  let i₀ : I := Classical.choice IsCofiltered.nonempty
  have hV' : L.π.app i₀ ⁻¹ᵁ V' i₀ = V := by
    change L.π.app i₀ ⁻¹ᵁ (pullback.snd (t.app i₀) p ⁻¹ᵁ W) =
      pullback.snd q p ⁻¹ᵁ W
    rw [← Scheme.Hom.comp_preimage, show L.π.app i₀ ≫ pullback.snd (t.app i₀) p =
      pullback.snd q p from pullback.lift_snd _ _ _]
  obtain ⟨i, u, hu⟩ := exists_actualClopen_mapPreimage_at_finiteStage A L Lc i₀ (V' i₀)
    (hV' ▸ hV)
  have h : A.map u ⁻¹ᵁ V' i₀ = V' i := by
    change A.map u ⁻¹ᵁ (pullback.snd (t.app i₀) p ⁻¹ᵁ W) =
      pullback.snd (t.app i) p ⁻¹ᵁ W
    rw [← Scheme.Hom.comp_preimage, show A.map u ≫ pullback.snd (t.app i₀) p =
      pullback.snd (t.app i) p from pullback.lift_snd _ _ _]
  have _ : IsClosedImmersion (V' i).ι := IsClosedImmersion.of_isPreimmersion _ (by
    rw [Scheme.Opens.range_ι]
    exact h ▸ hu)
  exact ⟨i, inferInstanceAs (IsProper ((V' i).ι ≫ pullback.fst (t.app i) p))⟩

end WP.AlgebraicGeometry.MarkedCurves
