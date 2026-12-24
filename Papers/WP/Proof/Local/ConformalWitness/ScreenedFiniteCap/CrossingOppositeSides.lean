import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.DenseCrossing
import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.FiniteSideUniqueness

/-! A literal one-waist Klein crossing reads opposite global complement
components whenever the same simple waist separates the actual quotient. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
open Set Metric MeasureTheory
open scoped UpperHalfPlane MatrixGroups Topology
namespace WP.V5.Local.ConformalWitness.ScreenedFiniteCap
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.BasedCarrier
open WP.V5.Local.WordGraphBorel WP.V5.Local.CutTree WP.V5.Stage1
open WP.Geometry.HyperbolicDirichlet WP.Geometry.HyperbolicGaussBonnet
open WP.Geometry.HyperbolicModel.ConvexDomain
open WP.Geometry.HyperbolicModel.FiniteCut (weighted_pos same_strict_sign)
open WP.Geometry.HyperbolicModel.Axial.CyclicCoordinates WP.Geometry.PlanarFaces
open WP.V5.Local.ConformalWitness.CompactTopology

private theorem wallValue_klein_chord {Γ : SurfaceGroup} {m : ℕ} (cut : Fin m → PSLAxis Γ)
    (L : LiftedWall Γ cut) (x y : ℍ) (t : unitInterval) :
    wallValue Γ cut L (kleinSegment x y t) =
      (1 - t.val) * wallValue Γ cut L x + t.val * wallValue Γ cut L y := by
  unfold wallValue
  rw [klein_kleinSegment, ← AffineMap.lineMap_apply_module,
    ContinuousAffineMap.apply_lineMap, AffineMap.lineMap_apply_ring]

/-- At every lift on the designated axis, a small open neighborhood is
covered by that axis and the two true upstairs components containing the
endpoints of the certified single crossing. -/
theorem singleWaistCrossing_covers_axis_germs
    (Γ : SurfaceGroup) (a : PSL2) (x y : ℍ)
    (hp : IsPrimitiveIn Γ.val.group a) (ha : IsAxial a) (hS : hasSimpleWaistTrace Γ a)
    (hCross : singleWaistCrossing Γ a x y) :
    ∀ z ∈ axisSet a, ∃ U : Set ℍ, IsOpen U ∧ z ∈ U ∧
      U ⊆ axisSet a ∪
        connectedComponentIn (translatedAxis Γ a)ᶜ x ∪
        connectedComponentIn (translatedAxis Γ a)ᶜ y := by
  obtain ⟨f,hf,P,hP,hF⟩ := ha
  let b : PSLAxis Γ :=
    ⟨⟨a,hp.1⟩,f,hf,P,hP,hF,fun c m hm he => hp.2.2 c.val c.property m hm (congrArg Subtype.val he)⟩
  let cut : Fin 1 → PSLAxis Γ := fun _ => b
  have hCut : IsSimpleCut Γ cut :=
    ⟨fun _ => (hasSimpleWaistTrace_iff_proj_injective Γ a hp.1 f hf P hP hF).mp hS,
      fun i j hn => (hn (Subsingleton.elim i j)).elim⟩
  let L : LiftedWall Γ cut := ⟨range f,0,1,by simp only [cut,b,Subgroup.coe_one,one_smul,Set.image_id']⟩
  have hAx : axisSet a = range f := axisSet_eq_range a f hf P hP hF
  have hL : axisSet a = L.val := hAx
  have hWalls : translatedAxis Γ a = ⋃ M : LiftedWall Γ cut, M.val := by
    ext z
    constructor
    · intro hz
      obtain ⟨g,w,hw,rfl⟩ := mem_iUnion.mp hz
      exact mem_iUnion.mpr ⟨⟨(fun p : ℍ => g.val • p) '' range f,0,g,rfl⟩,w,hAx ▸ hw,rfl⟩
    · intro hz
      obtain ⟨M,hM⟩ := mem_iUnion.mp hz
      obtain ⟨i,g,he⟩ := M.property
      rw [he] at hM
      obtain ⟨w,hw,rfl⟩ := hM
      exact mem_iUnion.mpr ⟨g,w,hAx.symm ▸ hw,rfl⟩
  have hOpen : cutOpen Γ cut = (translatedAxis Γ a)ᶜ := by
    rw [cutOpen, preimage_downstairsCut_eq_liftedWalls, ← hWalls]
  let X : CutPoint Γ cut := ⟨x,hOpen.symm ▸ hCross.1⟩
  let Y : CutPoint Γ cut := ⟨y,hOpen.symm ▸ hCross.2.1⟩
  obtain ⟨t,ht⟩ := hCross.2.2.1
  let w := kleinSegment x y t
  have hwL : w ∈ L.val := hL ▸ ht
  obtain ⟨c,d,_,⟨p,hpC,hpP⟩,⟨q,hqC,hqN⟩,hc,hd,hGerm⟩ := wall_two_chambers Γ cut hCut L
  obtain ⟨hpO,hpE⟩ := hpC
  obtain ⟨hqO,hqE⟩ := hqC
  have hxN := (mem_cutOpen_iff_wallValue Γ cut x).mp X.property L
  have hyN := (mem_cutOpen_iff_wallValue Γ cut y).mp Y.property L
  have hEnds : (0 < wallValue Γ cut L x ∧ wallValue Γ cut L y < 0) ∨
      (wallValue Γ cut L x < 0 ∧ 0 < wallValue Γ cut L y) := by
    have h0 := (wallValue_eq_zero_iff Γ cut L w).mpr hwL
    change wallValue Γ cut L (kleinSegment x y t) = 0 at h0
    rw [wallValue_klein_chord] at h0
    have hLeft : 0 ≤ 1 - t.val := sub_nonneg.mpr t.property.2
    have hRight : 0 ≤ t.val := t.property.1
    rcases lt_or_gt_of_ne hxN with hx | hx <;> rcases lt_or_gt_of_ne hyN with hy | hy
    · have hP := weighted_pos _ _ _ _ (neg_pos.mpr hx) (neg_pos.mpr hy) hLeft hRight (by ring)
      linarith only [hP,h0]
    · exact Or.inr ⟨hx,hy⟩
    · exact Or.inl ⟨hx,hy⟩
    · have hP := weighted_pos _ _ _ _ hx hy hLeft hRight (by ring)
      exact (hP.ne' h0).elim
  have hAlong (M : LiftedWall Γ cut) (hM : M ≠ L) (s : unitInterval) :
      0 < wallValue Γ cut M (kleinSegment x y s) ↔ 0 < wallValue Γ cut M w := by
    let g (v : unitInterval) := kleinSegment x y v
    have hg : Continuous g := (continuous_kleinSegment x).comp (continuous_const.prodMk continuous_id)
    have hNZ (z : ℍ) (hz : z ∈ range g) : wallValue Γ cut M z ≠ 0 := by
      obtain ⟨v,rfl⟩ := hz
      intro he
      have hHit := (wallValue_eq_zero_iff Γ cut M (g v)).mp he
      have hT : g v ∈ translatedAxis Γ a := by
        rw [hWalls]
        exact mem_iUnion.mpr ⟨M,hHit⟩
      have hML := hCross.2.2.2 v hT
      exact Set.disjoint_left.mp (native_lifted_walls_disjoint Γ cut hCut hM) hHit (hL ▸ hML)
    rcases same_strict_sign (isPreconnected_range hg) (wallValue Γ cut M)
        (wallValue_continuous Γ cut M).continuousOn hNZ (g s) (g t)
        (mem_range_self s) (mem_range_self t) with h | h
    · exact iff_of_true h.1 h.2
    · exact iff_of_false h.1.not_gt h.2.not_gt
  have hOther (M : LiftedWall Γ cut) (hM : M ≠ L)
      (v : Vertex Γ cut) (z : ℍ) (hz : z ∈ componentRegion Γ cut v)
      (hw : w ∈ closure (componentRegion Γ cut v)) :
      0 < wallValue Γ cut M z ↔ 0 < wallValue Γ cut M w := by
    have hNZ : wallValue Γ cut M w ≠ 0 := fun he =>
      Set.disjoint_left.mp (native_lifted_walls_disjoint Γ cut hCut hM)
        ((wallValue_eq_zero_iff Γ cut M w).mp he) hwL
    have hzNZ := (mem_cutOpen_iff_wallValue Γ cut z).mp hz.choose M
    rcases lt_or_gt_of_ne hzNZ with hn | hn
    · exact iff_of_false hn.not_gt ((closure_component_wallValue_nonpos Γ cut M v hz hn hw).not_gt)
    · exact iff_of_true hn (lt_of_le_of_ne (closure_component_wallValue_nonneg Γ cut M v hz hn hw) hNZ.symm)
  have hXother (M : LiftedWall Γ cut) (hM : M ≠ L) :
      (0 < wallValue Γ cut M x ↔ 0 < wallValue Γ cut M w) := by
    simpa only [kleinSegment_zero] using hAlong M hM ⟨0,by norm_num⟩
  have hYother (M : LiftedWall Γ cut) (hM : M ≠ L) :
      (0 < wallValue Γ cut M y ↔ 0 < wallValue Γ cut M w) := by
    simpa only [kleinSegment_one] using hAlong M hM ⟨1,by norm_num⟩
  have hPositive (z : CutPoint Γ cut) (hz : 0 < wallValue Γ cut L z.val)
      (hO : ∀ M : LiftedWall Γ cut, M ≠ L →
        (0 < wallValue Γ cut M z.val ↔ 0 < wallValue Γ cut M w)) :
      ConnectedComponents.mk z = c := by
    rw [← hpE]
    apply component_eq_of_wallSigns Γ cut
    intro M
    by_cases he : M = L
    · subst M
      exact iff_of_true hz hpP
    · exact (hO M he).trans (hOther M he c p ⟨hpO,hpE⟩ (frontier_subset_closure (hc hwL))).symm
  have hNegative (z : CutPoint Γ cut) (hz : wallValue Γ cut L z.val < 0)
      (hO : ∀ M : LiftedWall Γ cut, M ≠ L →
        (0 < wallValue Γ cut M z.val ↔ 0 < wallValue Γ cut M w)) :
      ConnectedComponents.mk z = d := by
    rw [← hqE]
    apply component_eq_of_wallSigns Γ cut
    intro M
    by_cases he : M = L
    · subst M
      exact iff_of_false hz.not_gt hqN.not_gt
    · exact (hO M he).trans (hOther M he d q ⟨hqO,hqE⟩ (frontier_subset_closure (hd hwL))).symm
  have hPair :
      (ConnectedComponents.mk X = c ∧ ConnectedComponents.mk Y = d) ∨
      (ConnectedComponents.mk X = d ∧ ConnectedComponents.mk Y = c) :=
    hEnds.imp
      (fun h => ⟨hPositive X h.1 hXother,hNegative Y h.2 hYother⟩)
      (fun h => ⟨hNegative X h.1 hXother,hPositive Y h.2 hYother⟩)
  have hSet : L.val ∪ componentRegion Γ cut c ∪ componentRegion Γ cut d =
      axisSet a ∪ connectedComponentIn (translatedAxis Γ a)ᶜ x ∪
        connectedComponentIn (translatedAxis Γ a)ᶜ y := by
    rw [← hL, ← hOpen]
    rcases hPair with ⟨hx,hy⟩ | ⟨hx,hy⟩
    · rw [componentRegion_eq_componentIn Γ cut c X hx, componentRegion_eq_componentIn Γ cut d Y hy]
    · rw [componentRegion_eq_componentIn Γ cut d X hx, componentRegion_eq_componentIn Γ cut c Y hy]
      change _ ∪ connectedComponentIn _ y ∪ connectedComponentIn _ x = _
      ac_rfl
  intro z hz
  obtain ⟨U,hU,hzU,h⟩ := hGerm z (hL ▸ hz)
  exact ⟨U,hU,hzU,hSet ▸ h⟩

/-- For a separating waist, a certified single crossing has endpoints in
the two distinct physical complement components. -/
theorem singleWaistCrossing_not_sameWaistSide_of_separates
    (Γ : SurfaceGroup) (a : PSL2) (x y : ℍ)
    (hp : IsPrimitiveIn Γ.val.group a) (ha : IsAxial a) (hS : hasSimpleWaistTrace Γ a)
    (hCross : singleWaistCrossing Γ a x y)
    (hSep : ∃ p : WaistSideRoot, p.val.1 = (Γ,a) ∧ waistSeparates p) :
    ¬sameWaistSide Γ a x y := by
  intro hxy
  let : DiscreteTopology (Deck Γ) := Γ.property.1
  let l := CoherentLift.classicalLift Γ.val.group Γ.property.2
  let T := projection Γ '' axisSet a
  let C := waistOpenSide Γ a x
  let : T2Space (OrbitSurface Γ) := native_t2Space Γ
  let : PathConnectedSpace ℍ := planeCoordinates.symm.pathConnectedSpace
  let : LocallyPathConnectedSpace ℍ := planeCoordinates.symm.locallyPathConnectedSpace
  let : PathConnectedSpace (OrbitSurface Γ) :=
    (isOpenQuotientMap_projection Γ).surjective.pathConnectedSpace (continuous_projection Γ)
  let : LocallyPathConnectedSpace (OrbitSurface Γ) :=
    (isOpenQuotientMap_projection Γ).isQuotientMap.locallyPathConnectedSpace
  have hT : IsClosed T := (isCompact_native_waist_trace Γ a hp.1 ha).isClosed
  have hNon : T.Nonempty := by
    obtain ⟨f,hf,P,hP,hF⟩ := ha
    unfold T
    rw [axisSet_eq_range a f hf P hP hF]
    exact (range_nonempty _).image _
  have hSame := (sameWaistSide_iff_native_component Γ l a hp.1 ha x y).mp hxy
  have hEq : waistOpenSide Γ a y = C := (connectedComponentIn_eq hSame).symm
  obtain ⟨p,hpV,hps⟩ := hSep
  let u := p.val.2
  have hu : u ∉ translatedAxis Γ a := by simpa only [u,hpV] using p.property.2.2
  have hOther : ∃ v : ℍ, v ∉ translatedAxis Γ a ∧ ¬sameWaistSide Γ a u v := by
    simpa only [waistSeparates,u,hpV] using hps
  obtain ⟨v,hv,huv⟩ := hOther
  have hvDiff : projection Γ v ∉ waistOpenSide Γ a u :=
    fun h => huv ((sameWaistSide_iff_native_component Γ l a hp.1 ha u v).mpr h)
  have hD : ∃ z : OrbitSurface Γ, z ∉ T ∧ z ∉ C := by
    by_cases h : projection Γ u ∈ C
    · have he : waistOpenSide Γ a u = C := (connectedComponentIn_eq h).symm
      exact ⟨projection Γ v,fun q => hv ((projection_mem_trace_iff Γ a v).mp q),he ▸ hvDiff⟩
    · exact ⟨projection Γ u,fun q => hu ((projection_mem_trace_iff Γ a u).mp q),h⟩
  obtain ⟨z,hzT,hzC⟩ := hD
  obtain ⟨w,hw,hWT⟩ := component_closure_meets_closed_complement T hT hNon z hzT
  obtain ⟨s,hs,hsW⟩ := hWT
  obtain ⟨U,hU,hsU,hCover⟩ := singleWaistCrossing_covers_axis_germs Γ a x y hp ha hS hCross s hs
  have hImg : IsOpen (projection Γ '' U) := (isOpenQuotientMap_projection Γ).isOpenMap _ hU
  obtain ⟨q,hq,hqZ⟩ := mem_closure_iff.mp hw _ hImg ⟨s,hsU,hsW⟩
  obtain ⟨r,hr,rfl⟩ := hq
  have hrT : projection Γ r ∉ T := connectedComponentIn_subset Tᶜ z hqZ
  have hrC : projection Γ r ∈ C := by
    have hf (w : ℍ) (h : r ∈ connectedComponentIn (translatedAxis Γ a)ᶜ w) :
        projection Γ r ∈ waistOpenSide Γ a w :=
      (sameWaistSide_iff_native_component Γ l a hp.1 ha w r).mp
        ⟨1,Γ.val.group.one_mem,by simpa only [one_smul] using
          (clearWaistChord_iff_lift_component Γ a ha w r).mpr h⟩
    rcases hCover hr with (h | h) | h
    · exact (hrT ⟨r,h,rfl⟩).elim
    · exact hf x h
    · exact hEq ▸ hf y h
  apply hzC
  change z ∈ connectedComponentIn Tᶜ (projection Γ x)
  rw [connectedComponentIn_eq hrC, ← connectedComponentIn_eq hqZ]
  exact mem_connectedComponentIn hzT

end WP.V5.Local.ConformalWitness.ScreenedFiniteCap
