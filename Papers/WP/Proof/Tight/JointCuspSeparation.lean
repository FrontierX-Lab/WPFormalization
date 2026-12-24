import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ReferenceOneCuffSeparating
import Papers.WP.Proof.Tight.JointCuspRead

/-! A two-component native cut gives a separating presentation on the
corresponding physical reference cuff. The single-axis argument extends
the one in ReferenceOneCuffSeparating to arbitrarily many other cuffs. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.V5.GenuineChildCut.CuspSeparation

open Set Function _root_.Topology
open scoped UpperHalfPlane MatrixGroups
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.FN
open WP.V5.Local.Statements WP.V5.Local.BorderedSource
open WP.V5.Local.MarkedReference WP.V5.Spectral.ActualCuspCountProof
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut FiniteCut.MarkedCut
open FiniteCut.GlobalFactory

theorem separating
    (R : SurfaceGroup) (a : PSLAxis R) (S : CutSides a)
    (ha : InjOn (projection R ∘ a.axis) (Ico 0 a.period))
    (hTwo : Nontrivial (CutTree.DownstairsVertex R (fun _ : Fin 1 => a))) :
    IsSeparatingCut S := by
  let cut : Fin 1 → PSLAxis R := fun _ => a
  have hCut : CutTree.IsSimpleCut R cut :=
    ⟨fun _ => ha,fun i j hij => (hij (Subsingleton.elim i j)).elim⟩
  let K : CutPoint a ≃ₜ CutTree.CutPoint R cut :=
    Homeomorph.setCongr (singleton_physical_cutOpen R a).symm
  let k := K.continuous.connectedComponentsMap
  have hK : Injective k := by
    intro c d he
    obtain ⟨x,rfl⟩ := ConnectedComponents.surjective_coe c
    obtain ⟨y,rfl⟩ := ConnectedComponents.surjective_coe d
    exact congrArg K.symm.continuous.connectedComponentsMap he
  have hRegion (c : CutComponent a) : CutTree.componentRegion R cut (k c) =
      componentRegion a c := by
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

open WP.External

variable {R : CofiniteSurfaceGroup} {n g : ℕ} {P : PeripheralSystem R.val n}
  (E : ReferencePants R P g) (l : SL2Lift (Deck R.val))
  [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]

set_option maxHeartbeats 1100000 in
-- Transport one separating edge along the original quotient homeomorphism.
theorem presentation (j : Fin 1 ↪ Fin (pantsDimension g n)) {D : MulticurveCutData n 1}
    (hD : D.components = 2)
    (hCut :
      let T := actualReferencePantsCut R l P E
      let a := T.classes ∘ j
      Nonempty ((cutData l.group a (T.injective.comp j.injective)
        (fun r => T.simple (j r)) (fun r s h => T.disjoint (j r) (j s) (j.injective.ne h))
        (actual_reference_native_finite_area R l)
        (peripheralCuspClassEquiv R.val l P)).Isomorphism D)) :
    SeparatingPresentation.{0} (E.sides (j 0)) := by
  classical
  let T := actualReferencePantsCut R l P E
  let a := T.classes ∘ j
  let e := FiniteCut.MarkedCut.componentEquiv l.group a (T.injective.comp j.injective)
    (fun r => T.simple (j r)) (fun r s h => T.disjoint (j r) (j s) (j.injective.ne h))
    (actual_reference_native_finite_area R l) (peripheralCuspClassEquiv R.val l P)
  obtain ⟨⟨d, _, _, _, _⟩⟩ := hCut
  let f := (e.trans d).trans (finCongr hD)
  let H := CoreSL.quotientHomeomorph R.val l
  let F := orderedCut l.group a
  let A : Fin 1 → PSLAxis R.val := fun _ => E.axis (j 0)
  have hTrace (i : Fin 1) :
      H '' Classes.trace l.group (a i) = pslAxisTrace R.val (A i) := by
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    dsimp only [a, Function.comp_apply]
    rw [T.class_eq, Classes.trace_classOf, Set.image_image]
    rfl
  have hSet (x : OrbitSurface l.group) :
      x ∈ complement l.group F ↔ H x ∈ (CutTree.downstairsCut R.val A)ᶜ := by
    change x ∉ cutTrace l.group F ↔ H x ∉ ⋃ i, pslAxisTrace R.val (A i)
    constructor
    · intro hx h
      obtain ⟨i, hi⟩ := mem_iUnion.mp h
      apply hx
      rw [← hTrace i] at hi
      obtain ⟨y, hy, he⟩ := hi
      exact ⟨a i, Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩, (H.injective he) ▸ hy⟩
    intro hx h
    obtain ⟨c, hc, hxc⟩ := h
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hc
    exact hx (mem_iUnion.mpr ⟨i, (hTrace i) ▸ mem_image_of_mem H hxc⟩)
  let q := f.symm.trans (CoreSL.componentEquiv (H.subtype hSet))
  have hTwo : Nontrivial (CutTree.DownstairsVertex R.val A) :=
    ⟨⟨q 0, q 1, q.injective.ne (by decide)⟩⟩
  rcases E.presentation (j 0) with h | ⟨S, _⟩
  · exact h
  exact (separating R.val _ _ (E.simple (j 0)) hTwo S.stableLetter S.sideImage).elim

end WP.V5.GenuineChildCut.CuspSeparation
end
