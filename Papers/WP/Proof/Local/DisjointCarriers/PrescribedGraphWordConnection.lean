import Papers.WP.Proof.Local.DisjointCarriers.GraphSeamWords
import Papers.WP.Proof.Local.DisjointCarriers.PrescribedTreeDevelopment

/-! A path along the actual spanning-tree seams has identity holonomy in
one planted coordinate, with all directed half-edge labels retained. -/

noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Stage1.DisjointCarriers
open WP.External WP.V5.Local WP.RandomGeometry.PlanarCut
open GraphSeam

variable {n r : ℕ} (D : MulticurveCutData n r)

section
variable {K : Type*} [Group K]
variable (A : Algebra (Fin D.components) (Fin r × Fin 2) K)
variable (hOrigin : ∀ e, A.origin e = D.edgeVertex e)
variable (hReverse : ∀ e, A.reverse e = (e.1, e.2.rev))

private def wordFromIdentitySeam (e : Fin r × Fin 2) {a b : Fin D.components}
    (ha : A.origin e = a) (hb : A.origin (A.reverse e) = b) : Word A a b :=
  ha ▸ hb ▸ Word.single A e

private theorem wordFromIdentitySeam_eval (e : Fin r × Fin 2) {a b : Fin D.components}
    (ha : A.origin e = a) (hb : A.origin (A.reverse e) = b) :
    (wordFromIdentitySeam D A e ha hb).eval = A.transition e := by
  subst a b
  exact Word.single_eval A e

include hOrigin hReverse in
private theorem adjacency_identity_word (T : SimpleGraph (Fin D.components))
    (label : T.edgeSet → Fin r) (hLabel : ∀ e, edgePair D (label e) = e.val)
    (hId : ∀ e j, A.transition (label e,j) = 1)
    {a b : Fin D.components} (h : T.Adj a b) : ∃ w : Word A a b, w.eval = 1 := by
  let i : T.edgeSet := ⟨s(a,b),T.mem_edgeSet.mpr h⟩
  have hp : s(D.edgeVertex (label i,0),D.edgeVertex (label i,1)) = s(a,b) := hLabel i
  rcases Sym2.eq_iff.mp hp with ⟨ha,hb⟩ | ⟨ha,hb⟩
  · let s₀ := (label i,(0:Fin 2))
    have h₀ : A.origin s₀ = a := (hOrigin _).trans ha
    have h₁ : A.origin (A.reverse s₀) = b := by
      rw [hOrigin,hReverse]
      exact hb
    exact ⟨wordFromIdentitySeam D A s₀ h₀ h₁,(wordFromIdentitySeam_eval D A s₀ h₀ h₁).trans (hId i 0)⟩
  · let s₁ := (label i,(1:Fin 2))
    have h₁ : A.origin s₁ = a := (hOrigin _).trans hb
    have h₀ : A.origin (A.reverse s₁) = b := by
      rw [hOrigin,hReverse]
      exact ha
    exact ⟨wordFromIdentitySeam D A s₁ h₁ h₀,(wordFromIdentitySeam_eval D A s₁ h₁ h₀).trans (hId i 1)⟩

include hOrigin hReverse in
/-- The literal spanning tree supplies an evaluationally trivial path
between every pair of original chambers. -/
theorem actual_spanning_tree_identity_words_of_group (T : SimpleGraph (Fin D.components)) (hT : T.IsTree)
    (label : T.edgeSet → Fin r) (hLabel : ∀ e, edgePair D (label e) = e.val)
    (hId : ∀ e j, A.transition (label e,j) = 1) : ∀ a b, ∃ w : Word A a b, w.eval = 1 := by
  intro a b
  obtain ⟨p,hPath,hUnique⟩ := hT.existsUnique_path a b
  clear hPath hUnique
  induction p with
  | nil => exact ⟨Word.here _ 1,rfl⟩
  | cons h p ih =>
    obtain ⟨s,hs⟩ := adjacency_identity_word D A hOrigin hReverse T label hLabel hId h
    obtain ⟨w,hw⟩ := ih
    exact ⟨s.append w,by simp [hs,hw]⟩

end

/-- The original PSL specialization retains its exact native interface. -/
theorem actual_spanning_tree_identity_words
    (A : Algebra (Fin D.components) (Fin r × Fin 2) PSL2)
    (hOrigin : ∀ e, A.origin e = D.edgeVertex e)
    (hReverse : ∀ e, A.reverse e = (e.1,e.2.rev))
    (T : SimpleGraph (Fin D.components)) (hT : T.IsTree)
    (label : T.edgeSet → Fin r) (hLabel : ∀ e, edgePair D (label e) = e.val)
    (hId : ∀ e j, A.transition (label e,j) = 1) : ∀ a b, ∃ w : Word A a b, w.eval = 1 :=
  actual_spanning_tree_identity_words_of_group D A hOrigin hReverse T hT label hLabel hId

#print axioms actual_spanning_tree_identity_words_of_group

end WP.V5.Stage1.DisjointCarriers
