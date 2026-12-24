import Mathlib.AlgebraicGeometry.SpreadingOut
import Papers.WP.Proof.AlgebraicGeometry.ActualStableCurveUniversalFibreCriterion
import Papers.WP.Proof.AlgebraicGeometry.ActualStableMarkedFinitePresentation

/-! For a closed projection, equality on the full local base spreads to
a neighborhood. The local test remembers nilpotents. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves

variable {S T X Y : Scheme.{0}} (p : X ⟶ T) (f g : X ⟶ Y)

/-- An open region on which two morphisms agree locally. It is universal
for test maps landing in that region. -/
def actualLocalAgreement (f g : X ⟶ Y) : X.Opens :=
  ⨆ (U : X.Opens) (_ : U.ι ≫ f = U.ι ≫ g), U

theorem actualLocalAgreement_comp {Z : Scheme.{0}} (a : Z ⟶ X)
    (ha : Set.range a ⊆ actualLocalAgreement f g) : a ≫ f = a ≫ g := by
  apply Scheme.hom_ext_of_forall
  intro z
  obtain ⟨U, h⟩ := TopologicalSpace.Opens.mem_iSup.mp (ha ⟨z, rfl⟩)
  obtain ⟨he, hz⟩ := TopologicalSpace.Opens.mem_iSup.mp h
  let W := a ⁻¹ᵁ U
  have hh : Set.range (W.ι ≫ a) ⊆ Set.range U.ι := by
    rintro _ ⟨y, rfl⟩
    exact ⟨⟨a (W.ι y), y.property⟩, rfl⟩
  let b := IsOpenImmersion.lift U.ι (W.ι ≫ a) hh
  have hb : b ≫ U.ι = W.ι ≫ a := IsOpenImmersion.lift_fac _ _ _
  refine ⟨W, hz, ?_⟩
  rw [← Category.assoc, ← Category.assoc, ← hb, Category.assoc, he, Category.assoc]

theorem actualAgreement_spread [UniversallyClosed p] [IsLocallyNoetherian X]
    (v : T ⟶ S) [Mono v] (t : T)
    (w : Spec (S.presheaf.stalk (v t)) ⟶ T)
    (hw : w ≫ v = S.fromSpecStalk (v t))
    (h : pullback.fst p w ≫ f = pullback.fst p w ≫ g) :
    ∃ U : T.Opens, t ∈ U ∧ ∀ {Z : Scheme.{0}} (a : Z ⟶ X),
      Set.range (a ≫ p) ⊆ U → a ≫ f = a ≫ g := by
  let V := actualLocalAgreement f g
  let U : T.Opens := ⟨(p '' ((V : Set X)ᶜ))ᶜ,
    (p.isClosedMap _ V.isOpen.isClosed_compl).isOpen_compl⟩
  refine ⟨U, ?_, ?_⟩
  · rintro ⟨x, hx, he⟩
    subst t
    let b := Spec.map (Scheme.Hom.stalkMap (p ≫ v) x)
    have hb : X.fromSpecStalk x ≫ p = b ≫ w := by
      apply (cancel_mono v).mp
      exact (Category.assoc _ _ _).trans
        ((Scheme.SpecMap_stalkMap_fromSpecStalk (p ≫ v)).symm.trans
          ((congrArg (b ≫ ·) hw.symm).trans (Category.assoc b w v).symm))
    have he : X.fromSpecStalk x ≫ f = X.fromSpecStalk x ≫ g := by
      have he' := congrArg (fun z => pullback.lift _ _ hb ≫ z) h
      exact (pullback.lift_fst_assoc _ _ hb f).symm.trans
        (he'.trans (pullback.lift_fst_assoc _ _ hb g))
    obtain ⟨W, hxW, hw'⟩ := spread_out_unique_of_isGermInjective' f g he
    exact hx (TopologicalSpace.Opens.mem_iSup.mpr
      ⟨W, TopologicalSpace.Opens.mem_iSup.mpr ⟨hw', hxW⟩⟩)
  · intro Z a ha
    apply actualLocalAgreement_comp
    rintro _ ⟨z, rfl⟩
    by_contra hn
    exact ha ⟨z, rfl⟩ ⟨a z, hn, rfl⟩

end WP.AlgebraicGeometry.MarkedCurves
