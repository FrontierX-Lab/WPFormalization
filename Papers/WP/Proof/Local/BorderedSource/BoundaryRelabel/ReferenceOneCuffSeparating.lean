import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.RelativeReferenceCuffSides
import Papers.WP.Proof.Local.BorderedSource.SingletonWaistComponents
import Papers.WP.Proof.Local.WeilPetersson.ReferencePants

/-! The actual sole cuff of a four-ended reference is separating,
with its original amalgam presentation. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Function Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Local.BorderedSource

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.FN
open WP.V5.Local.Statements

private theorem separating_single_axis_of_two_downstairs_components
    (R : SurfaceGroup) (a : PSLAxis R) (S : CutSides a)
    (ha : InjOn (projection R ∘ a.axis) (Ico 0 a.period))
    (hTwo : Nontrivial (CutTree.DownstairsVertex R (fun _ : Fin 1 => a))) :
    IsSeparatingCut S := by
  let cut : Fin 1 → PSLAxis R := fun _ => a
  have hCut : CutTree.IsSimpleCut R cut :=
    ⟨fun _ => ha,fun i j hij => (hij (Subsingleton.elim i j)).elim⟩
  let K : CutPoint a ≃ₜ CutTree.CutPoint R cut := Homeomorph.setCongr (singleton_physical_cutOpen R a).symm
  let k := K.continuous.connectedComponentsMap
  have hK : Injective k := by
    intro c d he
    obtain ⟨x,rfl⟩ := ConnectedComponents.surjective_coe c
    obtain ⟨y,rfl⟩ := ConnectedComponents.surjective_coe d
    exact congrArg K.symm.continuous.connectedComponentsMap he
  have hRegion (c : CutComponent a) : CutTree.componentRegion R cut (k c) = componentRegion a c := by
    ext x
    constructor
    · rintro ⟨hp,hX⟩
      refine ⟨K.symm ⟨x,hp⟩,?_,rfl⟩
      apply hK
      exact (congrArg ConnectedComponents.mk (K.apply_symm_apply ⟨x,hp⟩)).trans hX
    · rintro ⟨p,hp,rfl⟩
      exact ⟨(K p).property,congrArg k hp⟩
  have hDistinct : S.left ≠ S.right := by
    intro he
    obtain ⟨p,hpL⟩ := ConnectedComponents.surjective_coe S.left
    have hp : p.val ∈ componentRegion a S.left := ⟨p,hpL,rfl⟩
    obtain ⟨u,hu,heU⟩ := S.leftSide hp
    obtain ⟨v,hv,heV⟩ := S.rightSide (he ▸ hp)
    have he' := (isometry_smul ℍ S.normalization).injective (heU.trans heV.symm)
    subst v
    change u.re < 0 at hu
    change 0 < u.re at hv
    exact (not_lt_of_ge hv.le) hu
  let W : CutTree.LiftedWall R cut := CutTree.originalLiftedWall R cut 0 1
  have hW : W.val = range a.axis := by
    change (fun z : ℍ => ((1 : Deck R) : PSL2) • z) '' range a.axis = range a.axis
    simp only [Subgroup.coe_one,one_smul,image_id']
  obtain ⟨c,d,hcd,hc,hd,hAll⟩ := singleton_waist_downstairs_at_base_wall R a ha
  have hL : W.val ⊆ frontier (CutTree.componentRegion R cut (k S.left)) := by
    rw [hW,hRegion]
    exact S.leftFrontier
  have hR : W.val ⊆ frontier (CutTree.componentRegion R cut (k S.right)) := by
    rw [hW,hRegion]
    exact S.rightFrontier
  have hPair := CutTree.same_wall_neighbor_pairs R cut hCut W
    (fun he => hDistinct (hK he)) hcd hL hR (hW.symm ▸ hc) (hW.symm ▸ hd)
  have hDown : CutTree.downstairsComponent R cut (k S.left) ≠
      CutTree.downstairsComponent R cut (k S.right) := by
    intro he
    have he' : CutTree.downstairsComponent R cut c = CutTree.downstairsComponent R cut d := by
      rcases hPair with h | h
      · rwa [h.1,h.2] at he
      · rw [h.1,h.2] at he
        exact he.symm
    obtain ⟨p,q,hpq⟩ := hTwo.exists_pair_ne
    have hEq (z : CutTree.DownstairsVertex R cut) : z = CutTree.downstairsComponent R cut c :=
      (hAll z).elim id (fun hz => hz.trans he'.symm)
    exact hpq ((hEq p).trans (hEq q).symm)
  intro b hTranslate
  apply hDown
  obtain ⟨x,hx⟩ := ConnectedComponents.surjective_coe S.left
  have hx' : x.val ∈ componentRegion a S.left := ⟨x,hx,rfl⟩
  have hBx : (b : PSL2) • x.val ∈ componentRegion a S.right :=
    hTranslate ▸ mem_image_of_mem _ hx'
  obtain ⟨y,hy,hY⟩ := hBx
  rw [←hx,←hy]
  change ConnectedComponents.mk (CutTree.projectCutPoint R cut (K x)) =
    ConnectedComponents.mk (CutTree.projectCutPoint R cut (K y))
  apply congrArg ConnectedComponents.mk
  apply Subtype.ext
  change projection R x.val = projection R y.val
  rw [hY]
  exact (projection_smul R b x.val).symm

/-- The original one-cuff reference for the type `(0,4)` carries its
separating presentation on the actual sides of its selected cuff. -/
theorem original_four_cusp_reference_separating_presentation
    {R : CofiniteSurfaceGroup} {P : PeripheralSystem R.val 4}
    (D : ReferencePants R P 0) (i : Fin (pantsDimension 0 4)) :
    SeparatingPresentation.{0} (D.sides i) := by
  let _ : Subsingleton (Fin (pantsDimension 0 4)) := by
    change Subsingleton (Fin 1)
    infer_instance
  let cut : Fin 1 → PSLAxis R.val := fun _ => D.axis i
  have hSet : (CutTree.downstairsCut R.val cut)ᶜ = surfaceCutComplement D.axis := by
    ext q
    change (q ∉ ⋃ j : Fin 1, pslAxisTrace R.val (cut j)) ↔
      ∀ j, q ∉ curveTrace (D.axis j)
    constructor
    · intro h j hj
      have hJ : j = i := Subsingleton.elim _ _
      subst j
      exact h (mem_iUnion.mpr ⟨0,hj⟩)
    · intro h hCut
      obtain ⟨j,hj⟩ := mem_iUnion.mp hCut
      exact h i hj
  let K : CutTree.DownstairsPoint R.val cut ≃ₜ SurfaceCutPoint D.axis := Homeomorph.setCongr hSet
  let η := K.continuous.connectedComponentsMap
  have hEta : Surjective η := by
    intro c
    obtain ⟨q,rfl⟩ := ConnectedComponents.surjective_coe c
    exact ⟨ConnectedComponents.mk (K.symm q),congrArg ConnectedComponents.mk (K.apply_symm_apply q)⟩
  obtain ⟨a,ha⟩ := hEta (D.componentCount.symm 0)
  obtain ⟨b,hb⟩ := hEta (D.componentCount.symm 1)
  have hTwo : Nontrivial (CutTree.DownstairsVertex R.val cut) :=
    ⟨⟨a,b,fun he => (by decide : (0 : Fin 2) ≠ 1)
      (D.componentCount.symm.injective (ha.symm.trans ((congrArg η he).trans hb)))⟩⟩
  have hSep := separating_single_axis_of_two_downstairs_components R.val (D.axis i) (D.sides i)
    (D.simple i) hTwo
  rcases D.presentation i with h | ⟨S,_⟩
  · exact h
  · exact (hSep S.stableLetter S.sideImage).elim

#print axioms original_four_cusp_reference_separating_presentation

end WP.V5.Local.BorderedSource
