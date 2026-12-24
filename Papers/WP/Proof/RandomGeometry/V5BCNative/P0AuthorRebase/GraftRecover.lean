import Papers.WP.Proof.RandomGeometry.V5BCNative.P0AuthorRebase.GraftSupport

/-! Recover the retained inputs, filling the unused finite slot with the trivial tree. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.V5.Brownian.BC.P0AuthorRebase

open Common VertexRoot SourceTail P0RootProposal OrdinaryOffspring
open WP.V5.Brownian.BC.Geometry
open MeasureTheory Set Function

open RootForestAddresses

def nullTree : FiniteTree := ⟨.nil,WP.V5.BC.emptyCoordinates⟩

open _root_.Classical in
def fillOther (s : Shape) (i : BlackPort (redPatch s))
    (f : OtherBlackPort (redPatch s) i → FiniteTree) (j : LeafNodeIndex s) : FiniteTree :=
  if h : (blackNodeEquiv s).symm j ≠ i then f ⟨(blackNodeEquiv s).symm j,h⟩ else nullTree

def recover : RootInfiniteSeed → sourceSeed
  | ⟨⟨s,some (.inl ())⟩,x,i,f,v⟩ => ⟨s,x,blackNodeEquiv s i,fillOther s i f,v⟩
  | ⟨⟨_,none⟩,_,_,_,v⟩ => ⟨.nil,nullTree.2,(),fun _ => nullTree,v⟩
  | ⟨⟨_,some (.inr _)⟩,_,_,_,v⟩ => ⟨.nil,nullTree.2,(),fun _ => nullTree,v⟩

theorem measurable_recover : Measurable recover := by
  have hv (p : PatchShape) : Measurable (fun q : Σ i : BlackPort p,
      (OtherBlackPort p i → FiniteTree) × Spine (Real.pi / 2) => q.2.2) := by
    apply WP.V5.BC.measurable_sigma_sections
    intro i
    exact measurable_snd
  apply WP.V5.BC.measurable_sigma_sections
  rintro ⟨s,(_|(_|_))⟩
  · exact (measurable_sourceSeed_tuple .nil ()).comp
      (measurable_const.prodMk (measurable_const.prodMk
        ((hv _).comp measurable_snd)))
  · have h : Measurable (fun q : Σ i : BlackPort (redPatch s),
          (OtherBlackPort (redPatch s) i → FiniteTree) × Spine (Real.pi / 2) =>
        (blackNodeEquiv s q.1,fillOther s q.1 q.2.1,q.2.2)) := by
      apply WP.V5.BC.measurable_sigma_sections
      intro i
      dsimp only [Function.comp_def]
      apply Measurable.prodMk measurable_const
      apply Measurable.prodMk _ measurable_snd
      apply Measurable.of_eval
      intro j
      unfold fillOther
      split
      · exact (measurable_pi_apply _).comp measurable_fst
      · exact measurable_const
    exact (WP.V5.BC.measurable_sigma_inclusion s).comp
      (measurable_fst.prodMk (h.comp measurable_snd))
  · exact (measurable_sourceSeed_tuple .nil ()).comp
      (measurable_const.prodMk (measurable_const.prodMk
        ((hv _).comp measurable_snd)))

theorem sourceGraft_recover (d : RootInfiniteSeed) (hr : RootPortRed d.1) :
    sourceGraft (recover d) = d := by
  rcases d with ⟨⟨s,red⟩,x,i,f,v⟩
  change red = some (.inl ()) at hr
  subst red
  change graftSeed s x (blackNodeEquiv s i) (fillOther s i f) v = _
  unfold graftSeed
  generalize hi : blackNodeEquiv s i = j
  have hj : (blackNodeEquiv s).symm j = i := by rw [← hi,Equiv.symm_apply_apply]
  subst i
  have h : (fun a : OtherBlackPort (redPatch s) ((blackNodeEquiv s).symm j) =>
      fillOther s ((blackNodeEquiv s).symm j) f (blackNodeEquiv s a.val)) = f := by
    funext a
    unfold fillOther
    split
    next h => exact congrArg f (Subtype.ext ((blackNodeEquiv s).symm_apply_apply _))
    next h =>
      exact (h (by rw [Equiv.symm_apply_apply]; exact a.property)).elim
  rw [h]
  rfl

theorem assemble_agree (s : Shape) (x : Coordinates s) (i : LeafNodeIndex s)
    (f g : LeafNodeIndex s → FiniteTree) (v : Trajectory)
    (h : ∀ j, j ≠ i → f j = g j) :
    assemble s x i f v = assemble s x i g v := by
  induction s with
  | nil => rfl
  | node a l r hl hr =>
    cases a
    cases i with
    | inl i =>
      have hR : (fun j : LeafNodeIndex r => f (.inr j)) = fun j => g (.inr j) :=
        funext fun j => h (.inr j) (by simp)
      rw [assemble_left,assemble_left,hR]
      exact congrArg (consTrajectory _) (hl _ i _ _ fun j hj =>
        h (.inl j) (fun e => hj (Sum.inl.inj e)))
    | inr i =>
      have hL : (fun j : LeafNodeIndex l => f (.inl j)) = fun j => g (.inl j) :=
        funext fun j => h (.inl j) (by simp)
      rw [assemble_right,assemble_right,hL]
      exact congrArg (consTrajectory _) (hr _ i _ _ fun j hj =>
        h (.inr j) (fun e => hj (Sum.inr.inj e)))

end WP.V5.Brownian.BC.P0AuthorRebase
