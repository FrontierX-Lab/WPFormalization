import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicReturnJordanCap
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicCleanAnnularMeridian
import Papers.WP.Proof.Topology.Crosscut.UnitDiskCoordinates
import Papers.WP.Proof.Topology.PlanarSquareNormalization
import Papers.WP.Proof.Topology.JordanDiskComponentImage

/-! A rendered meridian cap aligns both original lifted arms on the same covering sheet. -/

noncomputable section
set_option autoImplicit false

open Filter Function Metric Set Topology Schoenflies WP.Topology.PlanarCrosscutClosedCells

namespace WP.Spectral.RelativeGeodesic

/-- The actual Jordan disk admits a global normalized planar chart. -/
theorem exists_chart_of_rendered_jordan_disk {J : Set Plane} (hJ : IsJordanCurve J) :
    ∃ e : Plane ≃ₜ Plane, e '' closedBall (0 : Plane) 1 = closedRegion J := by
  let S := sphere (0 : Plane) 1
  have hS := WP.Topology.DiskCrosscut.unitSphere_isJordan
  obtain ⟨v⟩ := hS.homeomorph hJ
  obtain ⟨e,he⟩ := jordan_schoenflies_of_homeomorph hS hJ v
  have hBorder : e '' S = J := by
    ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      simpa only [he ⟨x,hx⟩] using (v ⟨x,hx⟩).property
    · intro hy
      let x := v.symm ⟨y,hy⟩
      exact ⟨x.val,x.property,(he x).trans (congrArg Subtype.val (v.apply_symm_apply ⟨y,hy⟩))⟩
  have hD : closedBall (0 : Plane) 1 = closedRegion S := by
    change closedBall (0 : Plane) 1 = S ∪ inside S
    rw [show inside S = ball 0 1 from WP.Topology.DiskCrosscut.inside_unitSphere]
    ext x
    simp only [mem_closedBall,mem_union,mem_ball]
    exact le_iff_eq_or_lt
  refine ⟨e,?_⟩
  unfold closedRegion
  rw [hD,image_union,WP.Topology.PlanarSquareNormalization.image_inside,hBorder]

/-- Once a genuine rendered cap misses the puncture, two original lifted
arms beginning together have the same lifted endpoint whenever their
projected endpoints agree. The proof lifts the entire compact cap. -/
theorem original_meridian_arms_share_lifted_endpoint_of_rendered_cap
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y]
    (p : X → Y) (hp : IsCoveringMap p) (o : Plane)
    (render : Y ≃ₜ {x : Plane // x ≠ o}) {J : Set Plane}
    (hJ : IsJordanCurve J) (hOrigin : o ∉ closedRegion J)
    (L R : C(unitInterval,X)) (hStart : L 0 = R 0) (hEnd : p (L 1) = p (R 1))
    (hL : ∀ t, (render (p (L t))).val ∈ closedRegion J)
    (hR : ∀ t, (render (p (R t))).val ∈ closedRegion J) : L 1 = R 1 := by
  obtain ⟨e, he⟩ := exists_chart_of_rendered_jordan_disk hJ
  let B := closedBall (0 : Plane) 1
  have hNot (x : B) : e x.val ≠ o := fun h => hOrigin (h ▸ he.subset (mem_image_of_mem e x.property))
  let d : C(B,Y) := ⟨fun x => render.symm ⟨e x.val,hNot x⟩,
    render.symm.continuous.comp ((e.continuous.comp continuous_subtype_val).subtype_mk hNot)⟩
  have hD : Injective d := by
    intro x y h
    apply Subtype.ext
    apply e.injective
    have heq := congrArg (fun q : Y => (render q).val) h
    change (render (render.symm ⟨e x.val,hNot x⟩)).val = (render (render.symm ⟨e y.val,hNot y⟩)).val at heq
    simpa only [Homeomorph.apply_symm_apply] using heq
  let : CompactSpace B := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let : LocallyPathConnectedSpace B := (convex_closedBall (0 : Plane) 1).locallyPathConnectedSpace
  let index := (d.continuous.isClosedEmbedding hD).isEmbedding.toHomeomorph
  have hFind {x : Y} (hx : (render x).val ∈ closedRegion J) : x ∈ range d := by
    obtain ⟨z,hz,hxz⟩ := he.symm ▸ hx
    refine ⟨⟨z,hz⟩,render.injective ?_⟩
    change render (render.symm ⟨e z,hNot ⟨z,hz⟩⟩) = render x
    rw [render.apply_symm_apply]
    exact Subtype.ext hxz
  let A : C(unitInterval,B) := ⟨fun t => index.symm ⟨p (L t),hFind (hL t)⟩,
    index.symm.continuous.comp ((hp.continuous.comp L.continuous).subtype_mk _)⟩
  let D : C(unitInterval,B) := ⟨fun t => index.symm ⟨p (R t),hFind (hR t)⟩,
    index.symm.continuous.comp ((hp.continuous.comp R.continuous).subtype_mk _)⟩
  have hA (t : unitInterval) : d (A t) = p (L t) := congrArg Subtype.val (index.apply_symm_apply _)
  have hD' (t : unitInterval) : d (D t) = p (R t) := congrArg Subtype.val (index.apply_symm_apply _)
  let : ContractibleSpace B := (convex_closedBall (0 : Plane) 1).contractibleSpace ⟨(A 0).val,(A 0).property⟩
  obtain ⟨g,⟨hg0,hg⟩,_⟩ := hp.existsUnique_continuousMap_lifts d (A 0) (L 0) (hA 0).symm
  have hEqL : g ∘ A = L := hp.eq_of_comp_eq (g.continuous.comp A.continuous) L.continuous
    (funext fun t => (congrFun hg (A t)).trans (hA t)) 0 hg0
  have hBD0 : D 0 = A 0 := hD ((hD' 0).trans ((congrArg p hStart).symm.trans (hA 0).symm))
  have hEqR : g ∘ D = R := hp.eq_of_comp_eq (g.continuous.comp D.continuous) R.continuous
    (funext fun t => (congrFun hg (D t)).trans (hD' t)) 0
    ((congrArg g hBD0).trans (hg0.trans hStart))
  have hBD1 : A 1 = D 1 := hD ((hA 1).trans (hEnd.trans (hD' 1).symm))
  exact (congrFun hEqL 1).symm.trans ((congrArg g hBD1).trans (congrFun hEqR 1))

private theorem mapsTo_inside_of_charted_rendered_disk {X : Type*} [TopologicalSpace X]
    (k : ℂ ≃ₜ X) (render : X → Plane) (hRender : IsLocalHomeomorph render)
    {J : Set Plane} (hJ : IsJordanCurve J)
    (hBoundary : MapsTo render (frontier (k '' closedBall (0 : ℂ) 1)) J) :
    MapsTo render (interior (k '' closedBall (0 : ℂ) 1)) (inside J) := by
  let B := WP.Topology.JordanDisk.ClosedDisk
  let G : C(B,Plane) := ⟨fun x => render (k x.val),
    hRender.continuous.comp (k.continuous.comp continuous_subtype_val)⟩
  let i : ball (0 : ℂ) 1 → B := Set.inclusion ball_subset_closedBall
  have hi : Topology.IsOpenEmbedding i := Topology.IsOpenEmbedding.inclusion ball_subset_closedBall
    (isOpen_ball.preimage continuous_subtype_val)
  have hh : IsLocalHomeomorphOn (render ∘ k) univ := hRender.isLocalHomeomorphOn.comp
    k.isLocalHomeomorph.isLocalHomeomorphOn (fun _ _ => mem_univ _)
  have hc : IsLocalHomeomorphOn (G ∘ i) univ := hh.comp
    (isOpen_ball.isOpenEmbedding_subtypeVal.isLocalHomeomorph.isLocalHomeomorphOn)
    (fun _ _ => mem_univ _)
  have hLocal := hc.of_comp_right hi.isLocalHomeomorph.isLocalHomeomorphOn
  have hDom : i '' univ = WP.Topology.JordanDisk.diskInterior := by
    ext w
    constructor
    · rintro ⟨v,_,rfl⟩
      exact mem_ball_zero_iff.mp v.property
    · intro hw
      exact ⟨⟨w.val,mem_ball_zero_iff.mpr hw⟩,mem_univ _,Subtype.ext rfl⟩
  rw [hDom] at hLocal
  have hB (s : sphere (0 : ℂ) 1) : G (WP.Topology.JordanDisk.boundaryInclusion s) ∈ J := by
    apply hBoundary
    rw [← k.image_frontier, frontier_closedBall _ one_ne_zero]
    exact mem_image_of_mem k s.property
  have hImg := WP.Topology.JordanDisk.image_diskInterior_eq_inside G hLocal hB hJ
  rw [← k.image_interior, interior_closedBall _ one_ne_zero]
  rintro _ ⟨w,hw,rfl⟩
  exact hImg ▸ mem_image_of_mem G (show (⟨w,ball_subset_closedBall hw⟩ : B) ∈
    WP.Topology.JordanDisk.diskInterior from mem_ball_zero_iff.mp hw)

/-- A charted disk whose physical rendering has a Jordan boundary stays
inside that same rendered Jordan domain throughout its actual interior. -/
theorem mapsTo_actual_rendered_jordan_inside_of_charted_disk {X : Type*} [TopologicalSpace X]
    (k : ℂ ≃ₜ X) (render : X → Plane) (hRender : IsLocalHomeomorph render)
    {J : Set Plane} (hJ : IsJordanCurve J)
    (hBoundary : MapsTo render (frontier (k '' closedBall (0 : ℂ) 1)) J) :
    MapsTo render (interior (k '' closedBall (0 : ℂ) 1)) (inside J) :=
  mapsTo_inside_of_charted_rendered_disk k render hRender hJ hBoundary

section ActualCut

open scoped UpperHalfPlane MatrixGroups
open WP.Geometry.HyperbolicModel ConvexDomain FiniteCut PrimitiveAxisBridge
open WP.V5.Stage1.FermiCollar
open WP.External.ShortLoopStraighteningGeometry WP.Topology.SimpleLoopPrimitive

variable (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
  (F : Finset (Classes.Primitive Δ)) (z : ℍ) (hz : z ∈ cutOpen Δ F)

local notation "Γ" => pieceGroup Δ F z
local notation "C" => pieceDomain Δ F z
local notation "π" => OrbitSurface.projection Γ

include hz in
/-- A genuine clean cap rendered in the actual cyclic quotient yields the
original physical cut chart. The original arc and its original meridian
arm agree on one literal lift and retain their protected neighbors. -/
theorem exists_actual_cut_chart_of_rendered_clean_meridian {ι : Type*} [Finite ι]
    (γ : Γ) (o : Plane)
    (render : OrbitSurface (Subgroup.zpowers (γ : SL(2, ℝ))) ≃ₜ {x : Plane // x ≠ o})
    (J : Set Plane) (hJ : IsJordanCurve J) (hOrigin : o ∉ closedRegion J)
    (L R : C(unitInterval,ℍ)) (hStart : L 0 = R 0)
    (fixed : ι → ClosedLoop (OrbitSurface Γ)) (hNonNull : ∀ i, basedClass (fixed i) ≠ 1) :
    let K := Subgroup.zpowers (γ : SL(2, ℝ))
    let p := SubgroupLoops.inclusion K Γ (Subgroup.zpowers_le.mpr γ.property)
    let T := (fun x : OrbitSurface K => (render x).val) ⁻¹' closedRegion J
    let h (x : ℍ) := (render (OrbitSurface.projection K x)).val
    InjOn p T → p '' T ⊆ interior (imageDomain Γ C) →
    (∀ i, Disjoint (fixed i).trace (p '' T)) →
    (∀ t, h (L t) ∈ J) → (∀ t, h (R t) ∈ J) →
    h (L 1) = h (R 1) → Injective (h ∘ L) → Injective (h ∘ R) →
    (∀ y ∈ range (h ∘ L), y ∈ range (h ∘ R) → y = h (L 0) ∨ y = h (L 1)) →
    ∃ (k : ℂ ≃ₜ ℍ) (Ω : Set ℍ),
      L 1 = R 1 ∧ frontier (k '' closedBall (0 : ℂ) 1) = range L ∪ range R ∧
      k '' closedBall (0 : ℂ) 1 ⊆ Ω ∧ IsOpen Ω ∧ InjOn π Ω ∧
      Ω ⊆ cutComponent Δ F z ∧ π '' Ω ⊆ interior (imageDomain Γ C) ∧
      π '' interior (k '' closedBall (0 : ℂ) 1) ⊆ p '' ((fun x : OrbitSurface K => (render x).val) ⁻¹' inside J) ∧
      ∀ i, Disjoint (fixed i).trace (π '' Ω) := by
  let K := Subgroup.zpowers (γ : SL(2, ℝ))
  let hk : K ≤ Γ := Subgroup.zpowers_le.mpr γ.property
  let p := SubgroupLoops.inclusion K Γ hk
  let T := (fun x : OrbitSurface K => (render x).val) ⁻¹' closedRegion J
  let pK := OrbitSurface.projection K
  let h (x : ℍ) := (render (pK x)).val
  change InjOn p T → p '' T ⊆ interior (imageDomain Γ C) → _
  intro hInj hInside hProtect hLJ hRJ hEnd hLInj hRInj hMeet
  have hL (t : unitInterval) : h (L t) ∈ closedRegion J := Or.inl (hLJ t)
  have hR (t : unitInterval) : h (R t) ∈ closedRegion J := Or.inl (hRJ t)
  let : DiscreteTopology K := SubgroupLoops.discrete_of_le K Γ hk
  let : IsCancelSMul K ℍ := SubgroupLoops.free_of_le K Γ hk
  have hEndK : pK (L 1) = pK (R 1) := render.injective (Subtype.ext hEnd)
  have hEndLift := original_meridian_arms_share_lifted_endpoint_of_rendered_cap pK
    (OrbitSurface.projection_isCoveringMap K) o render hJ hOrigin L R hStart hEndK hL hR
  have hLiftProj (x : ℍ) : π x = p (pK x) := (SubgroupLoops.inclusion_projection K Γ hk x).symm
  have hProjA : π '' (range L ∪ range R) ⊆ p '' T := by
    rintro _ ⟨x,hx,rfl⟩
    refine ⟨pK x, ?_, (hLiftProj x).symm⟩
    rcases hx with ⟨t,rfl⟩ | ⟨t,rfl⟩
    · exact hL t
    · exact hR t
  have hSame {x y : ℍ} (hx : h x ∈ closedRegion J) (hy : h y ∈ closedRegion J) (he : π x = π y) :
      h x = h y := by
    rw [hLiftProj,hLiftProj] at he
    exact congrArg (fun w : OrbitSurface K => (render w).val) (hInj hx hy he)
  have hLπ : InjOn π (range L) := by
    rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩ he
    exact congrArg L (hLInj (hSame (hL x) (hL y) he))
  have hRπ : InjOn π (range R) := by
    rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩ he
    exact congrArg R (hRInj (hSame (hR x) (hR y) he))
  have hMeetπ (y : OrbitSurface Γ) (hyL : y ∈ π '' range L) (hyR : y ∈ π '' range R) :
      y = π (L 0) ∨ y = π (L 1) := by
    obtain ⟨_,⟨s,rfl⟩,hs⟩ := hyL
    obtain ⟨_,⟨t,rfl⟩,ht⟩ := hyR
    have hsR := hSame (hL s) (hR t) (hs.trans ht.symm)
    rcases hMeet (h (L s)) ⟨s,rfl⟩ ⟨t,hsR.symm⟩ with h' | h'
    · exact Or.inl (hs.symm.trans (congrArg (π ∘ L) (hLInj h')))
    · exact Or.inr (hs.symm.trans (congrArg (π ∘ L) (hLInj h')))
  have hCut : range L ∪ range R ⊆ cutComponent Δ F z := by
    intro x hx
    rw [← pieceDomain_interior_eq_component Δ F z hz, ← preimage_interior Γ C (pieceDomain_invariant Δ F z)]
    exact hInside (hProjA (mem_image_of_mem π hx))
  let c := fermiChart.trans (Complex.equivRealProdCLM.toHomeomorph.symm.trans
    WP.Topology.PlanarJordanBridge.complexPlaneHomeomorph)
  let AL : C(unitInterval,Plane) := ⟨c ∘ L, c.continuous.comp L.continuous⟩
  let AR : C(unitInterval,Plane) := ⟨c ∘ R, c.continuous.comp R.continuous⟩
  have hArcL : IsArcBetween (c '' range L) (c (L 0)) (c (L 1)) := by
    rw [← range_comp]
    exact WP.Topology.DiskCrosscut.range_isArcBetween AL
      (c.injective.comp (fun s t he => hLInj (congrArg h he)))
  have hArcR : IsArcBetween (c '' range R) (c (L 0)) (c (L 1)) := by
    rw [← range_comp, hStart, hEndLift]
    exact WP.Topology.DiskCrosscut.range_isArcBetween AR
      (c.injective.comp (fun s t he => hRInj (congrArg h he)))
  obtain ⟨k,Ω,hFront,hKΩ,hOpen,hπ,hΩ,hIn,hKeep⟩ := exists_actual_cut_bigon_chart_of_two_arcs
    Δ F z hz c (range L) (range R) (L 0) (L 1) hArcL hArcR hLπ hRπ hMeetπ hCut
    fixed hNonNull (fun i => (hProtect i).mono_right hProjA)
  have hValueOpen : IsLocalHomeomorph (Subtype.val : {x : Plane // x ≠ o} → Plane) :=
    (isClosed_singleton.isOpen_compl : IsOpen ({o} : Set Plane)ᶜ).isOpenEmbedding_subtypeVal.isLocalHomeomorph
  have hRender : IsLocalHomeomorph h := isLocalHomeomorph_iff_isLocalHomeomorphOn_univ.mpr
    (hValueOpen.isLocalHomeomorphOn.comp
      (render.isLocalHomeomorph.isLocalHomeomorphOn.comp
        (OrbitSurface.projection_isCoveringMap K).isLocalHomeomorph.isLocalHomeomorphOn
        (fun _ _ => mem_univ _)) (fun _ _ => mem_univ _))
  have hBoundary : MapsTo h (frontier (k '' closedBall (0 : ℂ) 1)) J := by
    rw [hFront]
    rintro _ (⟨t,rfl⟩ | ⟨t,rfl⟩)
    · exact hLJ t
    · exact hRJ t
  have hInt := mapsTo_inside_of_charted_rendered_disk k h hRender hJ hBoundary
  refine ⟨k,Ω,hEndLift,hFront,hKΩ,hOpen,hπ,hΩ,hIn,?_,hKeep⟩
  rintro _ ⟨x,hx,rfl⟩
  exact ⟨pK x,hInt hx,(hLiftProj x).symm⟩

end ActualCut


end WP.Spectral.RelativeGeodesic
