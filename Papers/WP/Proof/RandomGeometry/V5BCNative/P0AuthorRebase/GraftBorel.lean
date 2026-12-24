import Papers.WP.Proof.RandomGeometry.V5BCNative.P0AuthorRebase.Graft

/-! The finite substitution and infinite trajectory maps are jointly measurable. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.V5.Brownian.BC.P0AuthorRebase
open Common VertexRoot SourceTail P0RootProposal OrdinaryOffspring
open WP.V5.Brownian.BC.Geometry MeasureTheory Set Function
open scoped ENNReal

-- Local copy of the product argument in OrdinaryOffspring.MarkedBlackRootBorel.
private theorem measurable_sigma_prod {J A Y : Type*} {B : J → Type*}
    [Countable J] [∀ j, MeasurableSpace (B j)] [MeasurableSpace A] [MeasurableSpace Y]
    (f : Sigma B × A → Y)
    (hf : ∀ j, Measurable (fun x : B j × A => f (⟨j,x.1⟩,x.2))) : Measurable f := by
  classical
  have hm (i : J) :
      MeasurableEmbedding (fun x : B i => (⟨i,x⟩ : Sigma B)) := by
    have hInj : Function.Injective (fun x : B i => (⟨i,x⟩ : Sigma B)) :=
      fun _ _ h => eq_of_heq (Sigma.mk.inj h).2
    refine ⟨hInj,WP.V5.BC.measurable_sigma_inclusion i,?_⟩
    intro s hs
    apply MeasurableSpace.measurableSet_iInf.mpr
    intro j
    change MeasurableSet ((Sigma.mk j) ⁻¹' ((Sigma.mk i) '' s))
    by_cases h : j = i
    · subst j
      simpa only [Set.preimage_image_eq _ hInj] using hs
    · have he : (Sigma.mk j) ⁻¹' ((Sigma.mk i) '' s) = ∅ := by
        ext x
        simp only [mem_preimage,mem_image,mem_empty_iff_false,iff_false]
        rintro ⟨y,_,hy⟩
        exact h (congrArg Sigma.fst hy).symm
      rw [he]
      exact MeasurableSet.empty
  intro s hs
  have he : f ⁻¹' s = ⋃ j, (fun x : B j × A => (⟨j,x.1⟩,x.2)) ''
      ((fun x : B j × A => f (⟨j,x.1⟩,x.2)) ⁻¹' s) := by
    ext x
    simp only [mem_preimage,mem_iUnion,mem_image]
    constructor
    · intro hx
      exact ⟨x.1.1,(x.1.2,x.2),hx,by rcases x with ⟨⟨j,v⟩,a⟩; rfl⟩
    · rintro ⟨j,y,hy,rfl⟩
      exact hy
  rw [he]
  apply MeasurableSet.iUnion
  intro j
  exact ((hm j).prodMap MeasurableEmbedding.id).measurableSet_image.mpr (hf j hs)

theorem measurable_joinTrees :
    Measurable (fun p : FiniteTree × FiniteTree × (ℝ × ℝ) =>
      joinTrees p.2.2 p.1 p.2.1) := by
  apply measurable_sigma_prod
  intro l
  have h : Measurable (fun p : FiniteTree × Coordinates l × (ℝ × ℝ) =>
      joinTrees p.2.2 ⟨l,p.2.1⟩ p.1) := by
    apply measurable_sigma_prod
    intro r
    exact (WP.V5.BC.measurable_sigma_inclusion (B := Coordinates) (.node () l r)).comp
      ((WP.V5.BC.splitBranch l r).symm.measurable.comp
        (measurable_snd.snd.prodMk (measurable_snd.fst.prodMk measurable_fst)))
  exact h.comp (measurable_snd.fst.prodMk (measurable_fst.prodMk measurable_snd.snd))

theorem measurable_graft (s : Shape) :
    Measurable (fun p : Coordinates s × (LeafNodeIndex s → FiniteTree) =>
      graft s p.1 p.2) := by
  induction s with
  | nil => exact (measurable_pi_apply ()).comp measurable_snd
  | node v l r hl hr =>
    cases v
    simp only [graft_node]
    exact measurable_joinTrees.comp
      ((hl.comp (((WP.V5.BC.measurable_leftCoordinates l r).comp measurable_fst).prodMk
        (Measurable.of_eval (fun i => (measurable_pi_apply (Sum.inl i)).comp
          measurable_snd)))).prodMk
        ((hr.comp (((WP.V5.BC.measurable_rightCoordinates l r).comp measurable_fst).prodMk
          (Measurable.of_eval (fun i => (measurable_pi_apply (Sum.inr i)).comp
            measurable_snd)))).prodMk
          ((WP.V5.BC.measurable_firstAngles l r).comp measurable_fst)))

theorem measurable_assemble (s : Shape) (i : LeafNodeIndex s) :
    Measurable (fun p : Coordinates s × (LeafNodeIndex s → FiniteTree) × Trajectory =>
      assemble s p.1 i p.2.1 p.2.2) := by
  induction s with
  | nil => exact measurable_snd.snd
  | node v l r hl hr =>
    cases v
    let T := Coordinates (.node () l r) ×
      (LeafNodeIndex (.node () l r) → FiniteTree) × Trajectory
    have ma : Measurable (fun p : T => firstAngles l r p.1) :=
      (WP.V5.BC.measurable_firstAngles l r).comp measurable_fst
    have ml : Measurable (fun p : T => leftCoordinates l r p.1) :=
      (WP.V5.BC.measurable_leftCoordinates l r).comp measurable_fst
    have mr : Measurable (fun p : T => rightCoordinates l r p.1) :=
      (WP.V5.BC.measurable_rightCoordinates l r).comp measurable_fst
    have fl : Measurable (fun p : T => fun j : LeafNodeIndex l => p.2.1 (Sum.inl j)) :=
      Measurable.of_eval fun j => (measurable_pi_apply _).comp measurable_snd.fst
    have fr : Measurable (fun p : T => fun j : LeafNodeIndex r => p.2.1 (Sum.inr j)) :=
      Measurable.of_eval fun j => (measurable_pi_apply _).comp measurable_snd.fst
    cases i with
    | inl i =>
      simp only [assemble_left]
      exact measurable_consTrajectory.comp
        ((measurable_const.prodMk ((measurable_swap.comp ma).prodMk
          ((measurable_graft r).comp (mr.prodMk fr)))).prodMk
            ((hl i).comp (ml.prodMk (fl.prodMk measurable_snd.snd))))
    | inr i =>
      simp only [assemble_right]
      exact measurable_consTrajectory.comp
        ((measurable_const.prodMk (ma.prodMk
          ((measurable_graft l).comp (ml.prodMk fl)))).prodMk
            ((hr i).comp (mr.prodMk (fr.prodMk measurable_snd.snd))))

end WP.V5.Brownian.BC.P0AuthorRebase
