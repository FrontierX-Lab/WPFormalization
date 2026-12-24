import Papers.WP.Proof.AlgebraicGeometry.ActualFiniteStageClopenPartition
import Papers.WP.Proof.AlgebraicGeometry.ActualBaseChangedAffineTransitionLimit
import Papers.WP.Proof.AlgebraicGeometry.ActualFractionFieldAffineLimit
import Papers.WP.Proof.AlgebraicGeometry.ActualFiniteMorphismFiniteFieldExtension
import Mathlib.AlgebraicGeometry.Morphisms.Proper

/-! Disconnection of a proper family's original scalar extension is
witnessed on a literal finite base stage, retaining a clopen separation. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace WP.AlgebraicGeometry.MarkedCurves

/-- A nontrivial clopen separating a genuinely non-preconnected scheme. -/
theorem exists_actualScheme_nontrivialClopen {X : Scheme.{0}} (h : ¬ PreconnectedSpace ↥X) :
    ∃ U : Set X, IsClopen U ∧ U.Nonempty ∧ Uᶜ.Nonempty := by
  rw [preconnectedSpace_iff_clopen] at h
  push Not at h
  obtain ⟨U, hU, he, ht⟩ := h
  exact ⟨U, hU, he, Set.nonempty_compl.mpr ht⟩

private theorem partition_not_preconnected {X : Scheme.{0}} (A B : X.Opens)
    (hAB : A ⊔ B = ⊤) (hI : A ⊓ B = ⊥) (ha : A ≠ ⊥) (hb : B ≠ ⊥) :
    ¬ PreconnectedSpace ↥X := by
  have hC : ((A : Set X)ᶜ) = B := by
    ext x
    have h₁ : x ∈ A ∨ x ∈ B := show x ∈ A ⊔ B by rw [hAB]; exact Opens.mem_top x
    have h₂ : ¬ (x ∈ A ∧ x ∈ B) := by
      change x ∉ A ⊓ B
      rw [hI]
      exact fun h ↦ h
    exact ⟨fun hx ↦ h₁.resolve_left hx, fun hx ha' ↦ h₂ ⟨ha', hx⟩⟩
  have h : IsClopen (A : Set X) := ⟨isOpen_compl_iff.mp (hC.symm ▸ B.isOpen), A.isOpen⟩
  intro hX
  rcases (preconnectedSpace_iff_clopen.mp hX) A h with h0 | h1
  · exact ha (Opens.ext h0)
  · have hB : (B : Set X) = ∅ := hC.symm.trans (by rw [h1, Set.compl_univ])
    exact hb (Opens.ext hB)

set_option maxHeartbeats 550000 in
-- The base and total inverse-limit diagram structures must coincide definitionally.
/-- If the original scalar extension is not preconnected, the same proper
model already has a non-preconnected finite-stage scalar extension. -/
theorem exists_actualProperBaseChange_nonpreconnected_at_finiteStage
    {I : Type} [Category.{0} I] [IsCofiltered I] {S X : Scheme.{0}}
    (D : I ⥤ Scheme.{0}) (t : D ⟶ (Functor.const I).obj S)
    (p : X ⟶ S) [IsProper p] (c : Cone D) (q : c.pt ⟶ S)
    (hq : ∀ i, c.π.app i ≫ t.app i = q) (hc : IsLimit c)
    [∀ i, IsAffine (D.obj i)] [∀ {i j : I} (u : i ⟶ j), IsAffineHom (D.map u)]
    (h : ¬ PreconnectedSpace ↥(pullback q p)) :
    ∃ i : I, ¬ PreconnectedSpace ↥(pullback (t.app i) p) := by
  let D' := actualBaseChangedAffineTransitionDiagram D t p
  let C := actualBaseChangedAffineTransitionCone D t p c q hq
  let hC := actualBaseChangedAffineTransitionCone_isLimit D t p c q hq hc
  have _ {i j : I} (u : i ⟶ j) : IsAffineHom (D'.map u) := inferInstanceAs
    (IsAffineHom ((actualBaseChangedAffineTransitionDiagram D t p).map u))
  have _ (i : I) : CompactSpace ↥(D'.obj i) :=
    QuasiCompact.compactSpace_of_compactSpace (pullback.fst (t.app i) p)
  have _ (i : I) : QuasiSeparatedSpace ↥(D'.obj i) :=
    quasiSeparatedSpace_of_quasiSeparated (pullback.fst (t.app i) p)
  let : CompactSpace ↥C.pt := Scheme.compactSpace_of_isLimit D' C hC
  have h' : ¬ PreconnectedSpace ↥C.pt := h
  obtain ⟨U, hU, hn, hc'⟩ := exists_actualScheme_nontrivialClopen h'
  let A : C.pt.Opens := ⟨U, hU.isOpen⟩
  let B : C.pt.Opens := ⟨Uᶜ, hU.compl.isOpen⟩
  have hS : A ⊔ B = ⊤ := Opens.ext (Set.union_compl_self U)
  have hI : A ⊓ B = ⊥ := Opens.ext (Set.inter_compl_self U)
  obtain ⟨i, P, Q, hPQ, hDis, hP, hQ, _, _⟩ := exists_actualFiniteStage_clopenPartition D' C hC
    hU.isClosed.isCompact hU.compl.isClosed.isCompact hS hI
    (A.ne_bot_iff_nonempty.mpr hn) (B.ne_bot_iff_nonempty.mpr hc')
  exact ⟨i, partition_not_preconnected P Q hPQ hDis hP hQ⟩

variable (A K L : Type) [CommRing A] [IsDomain A] [Field K] [Field L]
  [Algebra A K] [IsFractionRing A K] [Algebra K L]

/-- Non-preconnectedness of the actual generic proper fibre already occurs
on an actual principal localization of its original domain. -/
theorem exists_actualProperFractionLocalization_nonpreconnected {X : Scheme.{0}}
    (p : X ⟶ Spec (CommRingCat.of A)) [IsProper p]
    (h : ¬ PreconnectedSpace ↥(pullback (Spec.map (CommRingCat.ofHom (algebraMap A K))) p)) :
    ∃ i : (FractionLocalizationIndex A)ᵒᵖ,
      ¬ PreconnectedSpace ↥(pullback ((actualFractionLocalizationSchemeBase A).app i) p) := by
  let D := (actualFractionLocalizationRingDiagram A).op ⋙ Scheme.Spec
  let t := actualFractionLocalizationSchemeBase A
  let c := actualFractionLocalizationSchemeCone A K
  let q := Spec.map (CommRingCat.ofHom (algebraMap A K))
  have _ {i j : (FractionLocalizationIndex A)ᵒᵖ} (u : i ⟶ j) : IsAffineHom (D.map u) := by
    change IsAffineHom (Spec.map ((actualFractionLocalizationRingDiagram A).map u.unop))
    infer_instance
  have _ (i : (FractionLocalizationIndex A)ᵒᵖ) : IsAffine (D.obj i) := by
    change IsAffine (Spec (CommRingCat.of (FractionLocalizationStage A i.unop)))
    infer_instance
  exact exists_actualProperBaseChange_nonpreconnected_at_finiteStage D t p c q
    (actualFractionLocalizationSchemeCone_base A K)
    (actualFractionLocalizationSchemeCone_isLimit A K) h

/-- Non-preconnectedness over an algebraic field extension already occurs
over an actual finite intermediate field. -/
theorem exists_actualProperFiniteFieldExtension_nonpreconnected [Algebra.IsAlgebraic K L]
    {X : Scheme.{0}} (p : X ⟶ Spec (CommRingCat.of K)) [IsProper p]
    (h : ¬ PreconnectedSpace ↥(pullback (Spec.map (CommRingCat.ofHom (algebraMap K L))) p)) :
    ∃ i : (Finset L)ᵒᵖ, let B := affineFiniteCoefficientAlgebra K L i.unop
      IsField B ∧ Module.Finite K B ∧
      ¬ PreconnectedSpace ↥(pullback ((actualFiniteFieldExtensionSchemeBase K L).app i) p) := by
  classical
  let D := (affineFiniteCoefficientRingDiagram K L).op ⋙ Scheme.Spec
  let t := actualFiniteFieldExtensionSchemeBase K L
  let c := affineFiniteCoefficientSchemeCone K L
  let q := Spec.map (CommRingCat.ofHom (algebraMap K L))
  have _ {i j : (Finset L)ᵒᵖ} (v : i ⟶ j) : IsAffineHom (D.map v) := by
    change IsAffineHom (Spec.map ((affineFiniteCoefficientRingDiagram K L).map v.unop))
    infer_instance
  have _ (i : (Finset L)ᵒᵖ) : IsAffine (D.obj i) := by
    change IsAffine (Spec (CommRingCat.of (affineFiniteCoefficientAlgebra K L i.unop)))
    infer_instance
  obtain ⟨i, hi⟩ := exists_actualProperBaseChange_nonpreconnected_at_finiteStage D t p c q
    (actualFiniteFieldExtensionSchemeBase_cone K L)
    (affineFiniteCoefficientSchemeCone_isLimit K L) h
  obtain ⟨hB, hF⟩ := actualFiniteCoefficientAlgebra_isField_finite K L i.unop
  exact ⟨i, hB, hF, hi⟩

end WP.AlgebraicGeometry.MarkedCurves
