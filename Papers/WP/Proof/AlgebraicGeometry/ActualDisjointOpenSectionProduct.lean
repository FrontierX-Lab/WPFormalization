import Papers.WP.Proof.AlgebraicGeometry.ActualClopenCoefficientExtension

/-! Restriction to a disjoint open decomposition identifies the original section ring
with the product of the section rings of its actual pieces. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace

namespace WP.AlgebraicGeometry.MarkedCurves

variable {X : Scheme.{0}} {ι : Type} (U : X.Opens) (V : ι → X.Opens)
  (hV : ∀ i, V i ≤ U)

/-- The original structure sections restrict to the literal product of the piecewise sections. -/
def actualDisjointOpenSectionRestriction : Γ(X, U) →+* ∀ i, Γ(X, V i) :=
  RingHom.pi (fun i => (X.presheaf.map (homOfLE (hV i)).op).hom)

/-- On a true disjoint cover this restriction ring map is an equivalence. -/
def actualDisjointOpenSectionProduct (hCover : U ≤ iSup V)
    (hDisjoint : Pairwise (fun i j => Disjoint (V i) (V j))) :
    Γ(X, U) ≃+* ∀ i, Γ(X, V i) := by
  let r := actualDisjointOpenSectionRestriction U V hV
  have compatible (t : ∀ i, Γ(X, V i)) : TopCat.Presheaf.IsCompatible X.presheaf V t := by
    intro i j
    by_cases h : i = j
    · subst j
      rfl
    · let _ : Subsingleton Γ(X, V i ⊓ V j) :=
        (hDisjoint h).eq_bot.symm ▸ inferInstanceAs (Subsingleton Γ(X, ⊥))
      exact Subsingleton.elim _ _
  have hr (t : ∀ i, Γ(X, V i)) : ∃! s : Γ(X, U), r s = t := by
    obtain ⟨s, hs, hUnique⟩ :=
      X.sheaf.existsUnique_gluing' V U (fun i => homOfLE (hV i)) hCover t (compatible t)
    refine ⟨s, funext hs, ?_⟩
    intro w hw
    exact hUnique w (fun i => congrFun hw i)
  refine RingEquiv.ofBijective r ⟨?_, fun t => (hr t).exists⟩
  intro x y hxy
  obtain ⟨z, _, he⟩ := hr (r y)
  exact (he x hxy).trans (he y rfl).symm

/-- The equivalence reads back the original restriction on every component. -/
theorem actualDisjointOpenSectionProduct_apply (hCover : U ≤ iSup V)
    (hDisjoint : Pairwise (fun i j => Disjoint (V i) (V j))) (s : Γ(X, U)) (i : ι) :
    actualDisjointOpenSectionProduct U V hV hCover hDisjoint s i =
      X.presheaf.map (homOfLE (hV i)).op s := rfl

end WP.AlgebraicGeometry.MarkedCurves
