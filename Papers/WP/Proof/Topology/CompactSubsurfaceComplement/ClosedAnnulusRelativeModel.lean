import Papers.WP.Proof.Topology.CompactSubsurfaceComplement.RelativeExterior
import Papers.WP.Proof.Topology.Annulus.LoopCircleEmbedding

/-! An actual embedded closed annulus gives the original relative
boundary annulus when precisely its attaching endpoint is omitted. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Function Topology
open scoped unitInterval

namespace WP.V5.Stage1.SupportRelativeCandidate

open WP.External.ShortLoopStraighteningGeometry

private theorem circleMap_range_relative {X : Type} [TopologicalSpace X] (f : ClosedLoop X) :
    range f.circleMap = f.trace := by
  ext a
  constructor
  · rintro ⟨q,rfl⟩
    obtain ⟨t,rfl⟩ := Quot.exists_rep q
    exact mem_range_self t
  · rintro ⟨t,rfl⟩
    exact mem_range_self (Quot.mk loopCircleEndpoint t)

/-- The interior and the physical endpoint of the same embedded closed
annulus form the actual region, with its zero endpoint as attachment. -/
theorem relativeBoundaryAnnulus_of_AnnulusBetween {X : Type} [TopologicalSpace X] [T2Space X]
    {f g : ClosedLoop X} (A : AnnulusBetween f g) :
    RelativeBoundaryAnnulus (range A.map \ f.trace) f.trace g.trace := by
  let S : Set (LoopCircle × I) := {a | 0 < a.2.val}
  let Z : Set (LoopCircle × I) := {a | a.2 = 0}
  have hZero : A.map '' Z = f.trace := by
    rw [←circleMap_range_relative]
    ext a
    constructor
    · rintro ⟨⟨s,t⟩,ht,rfl⟩
      have he : t = 0 := ht
      exact ⟨s,he.symm ▸ (A.boundary_zero s).symm⟩
    · rintro ⟨s,rfl⟩
      exact ⟨(s,0),rfl,A.boundary_zero s⟩
  have hOne : range (fun s => A.map (s,1)) = g.trace := by
    rw [←circleMap_range_relative]
    have h := funext A.boundary_one
    change (fun s => A.map (s,1)) = g.circleMap ∘ A.endReparam at h
    rw [h,A.endReparam.surjective.range_comp]
  have hComp : S = Zᶜ := by
    ext a
    change 0 < a.2.val ↔ a.2 ≠ 0
    exact ⟨fun h he => (ne_of_gt h) (congrArg Subtype.val he),
      fun h => lt_of_le_of_ne a.2.property.1 (fun h' => h (Subtype.ext h'.symm))⟩
  have hRange : A.map '' S = range A.map \ f.trace := by
    rw [hComp,image_compl_eq_range_sdiff_image A.injective,hZero]
  have hInterval : closure (Ioi (0 : I)) = univ := by
    have hImg : (Subtype.val : I → ℝ) '' Ioi (0 : I) = Ioc (0 : ℝ) 1 := by
      ext t
      constructor
      · rintro ⟨s,hs,rfl⟩
        exact ⟨hs,s.property.2⟩
      · intro ht
        let s : I := ⟨t,ht.1.le,ht.2⟩
        exact ⟨s,ht.1,rfl⟩
    rw [IsEmbedding.subtypeVal.closure_eq_preimage_closure_image,hImg,closure_Ioc (by norm_num)]
    exact eq_univ_of_forall fun a => a.property
  have hDense : closure S = univ := by
    have hS : S = (univ : Set LoopCircle) ×ˢ Ioi (0 : I) := by ext a; simp [S]
    rw [hS,closure_prod_eq,closure_univ,hInterval,univ_prod_univ]
  have hemb := (A.map.continuous.isClosedEmbedding A.injective)
  have hCl : closure (range A.map \ f.trace) = range A.map := by
    rw [←hRange,hemb.closure_image_eq,hDense,image_univ]
  let e := hemb.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hCl.symm)
  refine ⟨e,?_,?_,?_⟩
  · exact hRange
  · change range (fun z => A.map (z,0)) = f.trace
    exact (congrArg range (funext A.boundary_zero)).trans (circleMap_range_relative f)
  · exact hOne

end WP.V5.Stage1.SupportRelativeCandidate
