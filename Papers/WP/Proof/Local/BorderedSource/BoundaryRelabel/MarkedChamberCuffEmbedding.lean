import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualSimpleCuffSides

/-! In an actual chamber, the local lifted walls are precisely the
ambient walls that can meet it. The incident physical stabilizers embed
into the corresponding ambient stabilizers. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2700000

open Set Function Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Local.BorderedSource

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Joint WP.V5.Local.Representation
open WP.Geometry.HyperbolicModel.FiniteCut (same_strict_sign)

/-- A marked embedding taking the actual lifted internal cuff to the
ambient lift sends its two literal side groups into the corresponding
ambient physical side groups, with a possible exchange. -/
theorem marked_chamber_cuff_stabilizers_embed
    (R S : SurfaceGroup) (a : PSLAxis S) (b : PSLAxis R)
    (D : CutSides a) (E : CutSides b)
    (hb : InjOn (projection R ∘ b.axis) (Ico 0 b.period))
    (i : Deck S →* Deck R) (F : ℍ ≃ₜ ℍ)
    (hF : ∀ (d : Deck S) (z : ℍ), F ((d : PSL2) • z) = (i d : PSL2) • F z)
    (hAxis : F '' axisWall a = axisWall b)
    (C : Set ℍ) (hC : IsOpen C) (hConn : IsPreconnected C) (hBC : axisWall b ⊆ C)
    (hInv : ∀ d : Deck S, (fun z : ℍ => (i d : PSL2) • z) '' C = C)
    (hDistinct : ∀ d : Deck R, d ∉ i.range → Disjoint C ((fun z : ℍ => (d : PSL2) • z) '' C)) :
    (((componentStabilizer a D.left).map i ≤ componentStabilizer b E.left) ∧
      ((componentStabilizer a D.right).map i ≤ componentStabilizer b E.right)) ∨
    (((componentStabilizer a D.left).map i ≤ componentStabilizer b E.right) ∧
      ((componentStabilizer a D.right).map i ≤ componentStabilizer b E.left)) := by
  let G : Fin 1 → PSLAxis R := fun _ => b
  let cut := CutTree.cutOpen R G
  have hG : CutTree.IsSimpleCut R G :=
    ⟨fun _ => hb,fun j k h => (h (Subsingleton.elim j k)).elim⟩
  let W : CutTree.LiftedWall R G := CutTree.originalLiftedWall R G 0 1
  have hW : W.val = axisWall b := by
    change (fun z : ℍ => ((1 : Deck R) : PSL2) • z) '' range b.axis = range b.axis
    simp only [Subgroup.coe_one,one_smul,image_id']
  let J : CutPoint b ≃ₜ CutTree.CutPoint R G := Homeomorph.setCongr (singleton_physical_cutOpen R b).symm
  let j := J.continuous.connectedComponentsMap
  have hJ : Injective j := by
    intro v w h
    obtain ⟨p,rfl⟩ := ConnectedComponents.surjective_coe v
    obtain ⟨q,rfl⟩ := ConnectedComponents.surjective_coe w
    exact congrArg J.symm.continuous.connectedComponentsMap h
  have hRegion (v : CutComponent b) : CutTree.componentRegion R G (j v) = componentRegion b v := by
    ext x
    constructor
    · rintro ⟨hp,hX⟩
      refine ⟨J.symm ⟨x,hp⟩,?_,rfl⟩
      apply hJ
      exact (congrArg ConnectedComponents.mk (J.apply_symm_apply ⟨x,hp⟩)).trans hX
    · rintro ⟨p,hp,rfl⟩
      exact ⟨(J p).property,congrArg j hp⟩
  have hLocalWall (d : Deck S) :
      F '' ((fun z : ℍ => (d : PSL2) • z) '' axisWall a) =
        (fun z : ℍ => (i d : PSL2) • z) '' axisWall b := by
    rw [←hAxis,image_image,image_image]
    exact image_congr (fun z _ => hF d z)
  let B (v : CutComponent a) := F '' componentRegion a v
  have hLocal (v : CutComponent a) (d : Deck S) :
      Disjoint (B v) ((fun z : ℍ => (i d : PSL2) • z) '' axisWall b) := by
    rw [←hLocalWall]
    apply disjoint_left.mpr
    rintro _ ⟨p,hp,rfl⟩ ⟨z,hz,he⟩
    have hMem : p ∈ (fun z : ℍ => (d : PSL2) • z) '' axisWall a := F.injective he ▸ hz
    obtain ⟨x,_,rfl⟩ := hp
    exact x.property (mem_iUnion.mpr ⟨d,hMem⟩)
  have hExterior (d : Deck R) (hd : d ∉ i.range) :
      Disjoint C ((fun z : ℍ => (d : PSL2) • z) '' axisWall b) :=
    (hDistinct d hd).mono_right (image_mono hBC)
  have hCut (v : CutComponent a) : B v ∩ C ⊆ cut := by
    intro x hx
    apply (CutTree.mem_cutOpen_iff_wallValue R G x).mpr
    intro L he
    have hOn := (CutTree.wallValue_eq_zero_iff R G L x).mp he
    obtain ⟨_,d,hL⟩ := L.property
    change L.val = (fun z : ℍ => (d : PSL2) • z) '' axisWall b at hL
    rw [hL] at hOn
    by_cases h : d ∈ i.range
    · obtain ⟨g,rfl⟩ := h
      exact (disjoint_left.mp (hLocal v g) hx.1 hOn)
    · exact disjoint_left.mp (hExterior d h) hx.2 hOn
  have hLocalPre (v : CutComponent a) : IsPreconnected (B v) := by
    obtain ⟨p,hp⟩ := ConnectedComponents.surjective_coe v
    have h : {q : CutPoint a | ConnectedComponents.mk q = v} = connectedComponent p := by
      ext q
      rw [mem_ofPred_eq,←hp,ConnectedComponents.coe_eq_coe']
    change IsPreconnected (F '' (Subtype.val '' {q : CutPoint a | ConnectedComponents.mk q = v}))
    rw [h]
    exact (isPreconnected_connectedComponent.image _ continuous_subtype_val.continuousOn).image _
      F.continuous.continuousOn
  have hSame (v : CutComponent a) (x y : ℍ) (hx : x ∈ B v ∩ C) (hy : y ∈ B v ∩ C) :
      ConnectedComponents.mk (⟨x,hCut v hx⟩ : CutTree.CutPoint R G) =
        ConnectedComponents.mk (⟨y,hCut v hy⟩ : CutTree.CutPoint R G) := by
    apply CutTree.component_eq_of_wallSigns
    intro L
    obtain ⟨_,d,hL⟩ := L.property
    change L.val = (fun z : ℍ => (d : PSL2) • z) '' axisWall b at hL
    have hSign {A : Set ℍ} (hPre : IsPreconnected A) (hApart : Disjoint A L.val)
        (hxA : x ∈ A) (hyA : y ∈ A) :
        0 < CutTree.wallValue R G L x ↔ 0 < CutTree.wallValue R G L y := by
      have hNZ (p : ℍ) (hp : p ∈ A) : CutTree.wallValue R G L p ≠ 0 :=
        fun he => disjoint_left.mp hApart hp ((CutTree.wallValue_eq_zero_iff R G L p).mp he)
      rcases same_strict_sign hPre _ (CutTree.wallValue_continuous R G L).continuousOn hNZ x y hxA hyA with h | h
      · exact iff_of_true h.1 h.2
      · exact iff_of_false h.1.not_gt h.2.not_gt
    by_cases h : d ∈ i.range
    · obtain ⟨g,rfl⟩ := h
      exact hSign (hLocalPre v) (hL.symm ▸ hLocal v g) hx.1 hy.1
    · exact hSign hConn (hL.symm ▸ hExterior d h) hx.2 hy.2
  have hClosure (v : CutComponent a) (hv : axisWall a ⊆ frontier (componentRegion a v)) :
      W.val ⊆ closure (B v ∩ C) := by
    intro y hy
    have hyB : y ∈ closure (B v) := by
      obtain ⟨x,hx,rfl⟩ := (hW.trans hAxis.symm).subset hy
      rw [show B v = F '' componentRegion a v from rfl,←F.image_closure]
      exact ⟨x,frontier_subset_closure (hv hx),rfl⟩
    have hyC : y ∈ C := hBC (hW.subset hy)
    apply mem_closure_iff_nhds.mpr
    intro V hV
    obtain ⟨z,hz,hzB⟩ := mem_closure_iff_nhds.mp hyB (V ∩ C) (Filter.inter_mem hV (hC.mem_nhds hyC))
    exact ⟨z,hz.1,⟨hzB,hz.2⟩⟩
  let T : CutTree.CutPoint R G → CutPoint a := fun z => ⟨F.symm z.val,by
    change F.symm z.val ∉ translatedWalls a
    intro hz
    obtain ⟨d,hd⟩ := mem_iUnion.mp hz
    have h : z.val ∈ (fun p : ℍ => (i d : PSL2) • p) '' axisWall b :=
      (hLocalWall d).subset ⟨_,hd,F.apply_symm_apply _⟩
    have hz' : z.val ∈ cutComplement b := (singleton_physical_cutOpen R b).subset z.property
    exact hz' (mem_iUnion.mpr ⟨i d,h⟩)⟩
  have hT : Continuous T := (F.symm.continuous.comp continuous_subtype_val).subtype_mk _
  have hRead (v : CutComponent a) (p : ℍ) (hp : p ∈ B v ∩ C) :
      hT.connectedComponentsMap (ConnectedComponents.mk (⟨p,hCut v hp⟩ : CutTree.CutPoint R G)) = v := by
    obtain ⟨q,⟨u,hu,rfl⟩,rfl⟩ := hp.1
    change ConnectedComponents.mk (T ⟨F u.val,hCut v hp⟩) = v
    have he : T ⟨F u.val,hCut v hp⟩ = u := Subtype.ext (F.symm_apply_apply _)
    rwa [he]
  have hLocalDistinct : D.left ≠ D.right := by
    intro he
    obtain ⟨x,hx⟩ := ConnectedComponents.surjective_coe D.left
    have hxL : x.val ∈ componentRegion a D.left := ⟨x,hx,rfl⟩
    obtain ⟨p,hp,heP⟩ := D.leftSide hxL
    obtain ⟨q,hq,heQ⟩ := D.rightSide (he ▸ hxL)
    have hEq := (isometry_smul ℍ D.normalization).injective (heP.trans heQ.symm)
    subst q
    change p.re < 0 at hp
    change 0 < p.re at hq
    exact (not_lt_of_ge hq.le) hp
  have hTargetDistinct : E.left ≠ E.right := by
    intro he
    obtain ⟨x,hx⟩ := ConnectedComponents.surjective_coe E.left
    have hxL : x.val ∈ componentRegion b E.left := ⟨x,hx,rfl⟩
    obtain ⟨p,hp,heP⟩ := E.leftSide hxL
    obtain ⟨q,hq,heQ⟩ := E.rightSide (he ▸ hxL)
    have hEq := (isometry_smul ℍ E.normalization).injective (heP.trans heQ.symm)
    subst q
    change p.re < 0 at hp
    change 0 < p.re at hq
    exact (not_lt_of_ge hq.le) hp
  have hActual (v : CutComponent a) (hv : axisWall a ⊆ frontier (componentRegion a v)) :
      ∃ c : CutTree.Vertex R G, hT.connectedComponentsMap c = v ∧
        W.val ⊆ frontier (CutTree.componentRegion R G c) ∧
        ∀ d ∈ componentStabilizer a v, i d ∈ CutTree.componentStabilizer R G c := by
    have h0 : b.axis 0 ∈ W.val := hW.symm.subset (mem_range_self 0)
    obtain ⟨x,_,hx⟩ := mem_closure_iff_nhds.mp (hClosure v hv h0) univ
      (isOpen_univ.mem_nhds (mem_univ _))
    let c := ConnectedComponents.mk (⟨x,hCut v hx⟩ : CutTree.CutPoint R G)
    have hCsub : B v ∩ C ⊆ CutTree.componentRegion R G c :=
      fun y hy => ⟨hCut v hy,hSame v y x hy hx⟩
    refine ⟨c,hRead v x hx,?_,?_⟩
    · intro y hy
      refine ⟨closure_mono hCsub (hClosure v hv hy),fun hyI => ?_⟩
      have hyN := (CutTree.mem_cutOpen_iff_wallValue R G y).mp (interior_subset hyI).1 W
      exact hyN ((CutTree.wallValue_eq_zero_iff R G W y).mpr hy)
    · intro d hd
      have hdx : (i d : PSL2) • x ∈ B v ∩ C := by
        refine ⟨?_,hInv d ▸ mem_image_of_mem _ hx.2⟩
        obtain ⟨p,hp,rfl⟩ := hx.1
        have hdp : (d : PSL2) • p ∈ componentRegion a v := hd ▸ mem_image_of_mem _ hp
        exact ⟨_,hdp,hF d p⟩
      exact CutTree.mem_componentStabilizer_of_point R G c (i d) x (hCsub hx) (hCsub hdx)
  obtain ⟨v,hv,hvF,hvG⟩ := hActual D.left D.leftFrontier
  obtain ⟨w,hw,hwF,hwG⟩ := hActual D.right D.rightFrontier
  have hFront {v : CutComponent b} (hv : axisWall b ⊆ frontier (componentRegion b v)) :
      W.val ⊆ frontier (CutTree.componentRegion R G (j v)) := by rwa [hW,hRegion]
  have hPair := CutTree.same_wall_neighbor_pairs R G hG W
    (fun h => hLocalDistinct (hv.symm.trans ((congrArg hT.connectedComponentsMap h).trans hw)))
    (fun h => hTargetDistinct (hJ h)) hvF hwF (hFront E.leftFrontier) (hFront E.rightFrontier)
  have hGroup {u : CutComponent a} {z : CutTree.Vertex R G} {v : CutComponent b}
      (h : z = j v) (hSub : ∀ d ∈ componentStabilizer a u, i d ∈ CutTree.componentStabilizer R G z) :
      (componentStabilizer a u).map i ≤ componentStabilizer b v := by
    rintro _ ⟨g,hg,rfl⟩
    have he := (CutTree.mem_componentStabilizer_iff_region R G z (i g)).mp (hSub g hg)
    rwa [h,hRegion] at he
  rcases hPair with h | h
  · exact Or.inl ⟨hGroup h.1 hvG,hGroup h.2 hwG⟩
  · exact Or.inr ⟨hGroup h.1 hvG,hGroup h.2 hwG⟩

#print axioms marked_chamber_cuff_stabilizers_embed

end WP.V5.Local.BorderedSource
