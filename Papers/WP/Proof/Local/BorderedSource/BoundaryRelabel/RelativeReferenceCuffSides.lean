import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualCutGraphGeneration
import Papers.WP.Proof.Local.WeilPetersson.GeodesicCut

/-! Matching the actual selected lifted cuff matches both incident
vertex groups by the same deck conjugator. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

open Set Function Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Local.BorderedSource

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint
open WP.V5.Local.FN

/-- The Fenchel–Nielsen and cut-tree descriptions use the same literal
single lifted cuff complement. -/
theorem singleton_physical_cutOpen (R : SurfaceGroup) (a : PSLAxis R) :
    CutTree.cutOpen R (fun _ : Fin 1 => a) = cutComplement a := by
  change (projection R ⁻¹' CutTree.downstairsCut R (fun _ : Fin 1 => a))ᶜ = _
  rw [CutTree.preimage_downstairsCut_eq_liftedWalls]
  apply congrArg (fun s : Set ℍ => sᶜ)
  change (⋃ L : CutTree.LiftedWall R (fun _ : Fin 1 => a),L.val) = translatedWalls a
  ext p
  simp only [translatedWalls,mem_iUnion]
  constructor
  · rintro ⟨L,hL⟩
    obtain ⟨_,g,hg⟩ := L.property
    exact ⟨g,hg ▸ hL⟩
  · rintro ⟨g,hg⟩
    exact ⟨⟨_,0,g,rfl⟩,hg⟩

/-- The same base wall on two marked planes carries their actual
adjacent chamber regions, allowing the two sides to be exchanged. -/
theorem actual_normalized_cuff_side_regions_transport
    (R : SurfaceGroup) (a b : PSLAxis R) (D : CutSides a) (E : CutSides b)
    (hb : InjOn (projection R ∘ b.axis) (Ico 0 b.period))
    (F : ℍ ≃ₜ ℍ) (e : MulAut (Deck R))
    (hE : ∀ (d : Deck R) (z : ℍ), F ((d : PSL2) • z) = (e d : PSL2) • F z)
    (hAxis : F '' axisWall a = axisWall b) :
    (F '' componentRegion a D.left = componentRegion b E.left ∧
      F '' componentRegion a D.right = componentRegion b E.right) ∨
    (F '' componentRegion a D.left = componentRegion b E.right ∧
      F '' componentRegion a D.right = componentRegion b E.left) := by
  have hLines : F '' translatedWalls a = translatedWalls b := by
    rw [translatedWalls,Set.image_iUnion]
    ext p
    simp only [translatedWalls,mem_iUnion]
    have h (d : Deck R) : F '' ((fun z : ℍ => (d : PSL2) • z) '' axisWall a) =
        (fun z : ℍ => (e d : PSL2) • z) '' axisWall b := by
      rw [← hAxis,image_image,image_image]
      exact image_congr (fun z _ => hE d z)
    constructor
    · rintro ⟨d,hd⟩
      exact ⟨e d,h d ▸ hd⟩
    · rintro ⟨d,hd⟩
      obtain ⟨c,rfl⟩ := e.surjective d
      exact ⟨c,(h c).symm ▸ hd⟩
  have hOpen : F '' cutComplement a = cutComplement b := by
    change F '' (translatedWalls a)ᶜ = (translatedWalls b)ᶜ
    rw [F.image_compl,hLines]
  let J : CutPoint a ≃ₜ CutPoint b := F.subtype fun p => by
    rw [← hOpen]
    exact F.injective.mem_set_image.symm
  let j := J.continuous.connectedComponentsMap
  let k := J.symm.continuous.connectedComponentsMap
  have hK : LeftInverse k j := by
    intro c
    obtain ⟨p,rfl⟩ := ConnectedComponents.surjective_coe c
    change ConnectedComponents.mk (J.symm (J p)) = _
    rw [J.symm_apply_apply]
  have hImage (c : CutComponent a) : F '' componentRegion a c = componentRegion b (j c) := by
    ext x
    constructor
    · rintro ⟨_,⟨p,hp,rfl⟩,rfl⟩
      exact ⟨J p,congrArg j hp,rfl⟩
    · rintro ⟨p,hp,rfl⟩
      refine ⟨(J.symm p).val,⟨J.symm p,?_,rfl⟩,?_⟩
      · exact (congrArg k hp).trans (hK c)
      · exact congrArg Subtype.val (J.apply_symm_apply p)
  have hSides (c : CutComponent a) (hc : axisWall a ⊆ frontier (componentRegion a c)) :
      axisWall b ⊆ frontier (componentRegion b (j c)) := by
    have h := image_mono (f := F) hc
    rwa [hAxis,F.image_frontier,hImage] at h
  have hDistinct {w : PSLAxis R} (L : CutSides w) : L.left ≠ L.right := by
    intro he
    obtain ⟨p,hpL⟩ := ConnectedComponents.surjective_coe L.left
    have hp : p.val ∈ componentRegion w L.left := ⟨p,hpL,rfl⟩
    obtain ⟨u,hu,heU⟩ := L.leftSide hp
    obtain ⟨v,hv,heV⟩ := L.rightSide (he ▸ hp)
    have he' := (isometry_smul ℍ L.normalization).injective (heU.trans heV.symm)
    subst v
    change u.re < 0 at hu
    change 0 < u.re at hv
    exact (not_lt_of_ge hv.le) hu
  let cut : Fin 1 → PSLAxis R := fun _ => b
  have hCut : CutTree.IsSimpleCut R cut := by
    refine ⟨fun _ => hb,fun i j h => ?_⟩
    exact (h (Subsingleton.elim _ _)).elim
  let K : CutPoint b ≃ₜ CutTree.CutPoint R cut := Homeomorph.setCongr (singleton_physical_cutOpen R b).symm
  let k₀ := K.continuous.connectedComponentsMap
  have hInject : Injective k₀ := by
    intro c d he
    obtain ⟨x,rfl⟩ := ConnectedComponents.surjective_coe c
    obtain ⟨y,rfl⟩ := ConnectedComponents.surjective_coe d
    exact congrArg K.symm.continuous.connectedComponentsMap he
  have hRegion (c : CutComponent b) : CutTree.componentRegion R cut (k₀ c) = componentRegion b c := by
    ext x
    constructor
    · rintro ⟨hp,hX⟩
      refine ⟨K.symm ⟨x,hp⟩,?_,rfl⟩
      apply hInject
      exact (congrArg ConnectedComponents.mk (K.apply_symm_apply ⟨x,hp⟩)).trans hX
    · rintro ⟨p,hp,rfl⟩
      exact ⟨(K p).property,congrArg k₀ hp⟩
  let axis : CutTree.LiftedWall R cut := CutTree.originalLiftedWall R cut 0 1
  have hAxis' : axis.val = axisWall b := by
    change (fun z : ℍ => ((1 : Deck R) : PSL2) • z) '' range b.axis = range b.axis
    simp only [Subgroup.coe_one,one_smul,image_id']
  have hF (c : CutComponent b) (h : axisWall b ⊆ frontier (componentRegion b c)) :
      axis.val ⊆ frontier (CutTree.componentRegion R cut (k₀ c)) := by rwa [hAxis',hRegion]
  have hPair := CutTree.same_wall_neighbor_pairs R cut hCut axis
    (fun he => hDistinct D (hK.injective (hInject he)))
    (fun he => hDistinct E (hInject he))
    (hF _ (hSides _ D.leftFrontier)) (hF _ (hSides _ D.rightFrontier))
    (hF _ E.leftFrontier) (hF _ E.rightFrontier)
  rcases hPair with h | h
  · exact Or.inl ⟨(hImage _).trans (congrArg (componentRegion b) (hInject h.1)),
      (hImage _).trans (congrArg (componentRegion b) (hInject h.2))⟩
  · exact Or.inr ⟨(hImage _).trans (congrArg (componentRegion b) (hInject h.1)),
      (hImage _).trans (congrArg (componentRegion b) (hInject h.2))⟩

/-- Transport of one whole actual chamber transports its full literal
stabilizer, by the same marked deck automorphism. -/
theorem actual_cuff_region_stabilizer_transport
    (R : SurfaceGroup) (a b : PSLAxis R) (v : CutComponent a) (w : CutComponent b)
    (F : ℍ ≃ₜ ℍ) (e : MulAut (Deck R))
    (hE : ∀ (d : Deck R) (z : ℍ), F ((d : PSL2) • z) = (e d : PSL2) • F z)
    (hC : F '' componentRegion a v = componentRegion b w) :
    (componentStabilizer a v).map e.toMonoidHom = componentStabilizer b w := by
  have hMem (g : Deck R) : g ∈ componentStabilizer a v ↔ e g ∈ componentStabilizer b w := by
    change (fun z : ℍ => (g : PSL2) • z) '' componentRegion a v = componentRegion a v ↔
      (fun z : ℍ => (e g : PSL2) • z) '' componentRegion b w = componentRegion b w
    have h : F '' ((fun z : ℍ => (g : PSL2) • z) '' componentRegion a v) =
        (fun z : ℍ => (e g : PSL2) • z) '' (F '' componentRegion a v) := by
      rw [image_image,image_image]
      exact image_congr fun z _ => hE g z
    rw [← hC,← h,F.injective.image_injective.eq_iff]
  ext g
  constructor
  · rintro ⟨d,hd,rfl⟩
    exact (hMem d).mp hd
  · intro hg
    obtain ⟨d,rfl⟩ := e.surjective g
    exact ⟨d,(hMem d).mpr hg,rfl⟩

#print axioms singleton_physical_cutOpen
#print axioms actual_normalized_cuff_side_regions_transport
#print axioms actual_cuff_region_stabilizer_transport

end WP.V5.Local.BorderedSource
