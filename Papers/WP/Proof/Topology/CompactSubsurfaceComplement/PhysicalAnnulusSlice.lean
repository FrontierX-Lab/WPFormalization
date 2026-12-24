import Papers.WP.Proof.Topology.CompactSubsurfaceComplement.ClosedAnnulusRelativeModel
import Papers.WP.Proof.External.ArbitraryQuotientEssentialAnnulus

/-! The annular slice between the original essential attaching curve and
the physical circle in a punctured rendering has the exact relative
closed annulus with both original endpoint incidences. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Function Topology Metric
open scoped unitInterval

namespace WP.V5.Stage1.SupportRelativeCandidate

open WP.External.ShortLoopStraighteningGeometry WP.External.ShortComplementaryRegionGeometry
open WP.Topology.SimpleLoopPrimitive WP.Topology.ActualEssentialAnnulus

private def relative_planeInclusion : C(PuncturedPlane,ℂ) :=
  ⟨Subtype.val,continuous_subtype_val⟩

private def physical_unit_point (t : LoopCircle) : PuncturedPlane :=
  ⟨(circleDomain t).val,fun hz => by
    have hn := mem_sphere_zero_iff_norm.mp (circleDomain t).property
    norm_num [hz] at hn⟩

private def physical_unit_loop : ClosedLoop PuncturedPlane :=
  ⟨⟨fun t => physical_unit_point (Quot.mk loopCircleEndpoint t),
      ((continuous_subtype_val.comp circleDomain.continuous).subtype_mk _).comp continuous_quot_mk⟩,
    congrArg physical_unit_point (Quot.sound ⟨rfl,rfl⟩)⟩

private theorem physical_unit_trace : physical_unit_loop.trace = {p | ‖p.val‖ = 1} := by
  ext z
  constructor
  · rintro ⟨t,rfl⟩
    exact mem_sphere_zero_iff_norm.mp (circleDomain (Quot.mk loopCircleEndpoint t)).property
  · intro hz
    let s : UnitSphere := ⟨z.val,mem_sphere_zero_iff_norm.mpr hz⟩
    obtain ⟨t,ht⟩ := Quot.exists_rep (circleDomain.symm s)
    refine ⟨t,Subtype.ext ?_⟩
    change (circleDomain (Quot.mk loopCircleEndpoint t)).val = z.val
    rw [ht,circleDomain.apply_symm_apply]

private def physical_unit_disk : DiskBoundedBy (mapLoop relative_planeInclusion physical_unit_loop) where
  map := ⟨Subtype.val,continuous_subtype_val⟩
  embedding := IsEmbedding.subtypeVal
  circle := circleDomain
  boundary := by
    intro s
    obtain ⟨t,rfl⟩ := Quot.exists_rep s
    rfl
  inner_open := by
    have hEq : (Subtype.val : ClosedDisk → ℂ) '' {z | dist z.val 0 < 1} = ball (0 : ℂ) 1 := by
      ext p
      constructor
      · rintro ⟨z,hz,rfl⟩
        exact hz
      · intro hp
        exact ⟨⟨p,ball_subset_closedBall hp⟩,hp,rfl⟩
    change IsOpen ((Subtype.val : ClosedDisk → ℂ) '' {z | dist z.val 0 < 1})
    rw [hEq]
    exact isOpen_ball
  frontier_eq := by
    change frontier (range (Subtype.val : ClosedDisk → ℂ)) = (mapLoop relative_planeInclusion physical_unit_loop).trace
    rw [Subtype.range_val,show ClosedDisk = closedBall (0 : ℂ) 1 from rfl,
      frontier_closedBall _ one_ne_zero,mapLoop_trace,physical_unit_trace]
    ext z
    constructor
    · intro h
      have hn := mem_sphere_zero_iff_norm.mp h
      exact ⟨⟨z,fun hz => by norm_num [hz] at hn⟩,hn,rfl⟩
    · rintro ⟨q,hq,rfl⟩
      exact mem_sphere_zero_iff_norm.mpr hq

set_option maxHeartbeats 2000000 in
/-- Exact clipping of an ambient cyclic exterior by the physical
unit circle. The outer Jordan disk is the actual essential attaching
curve's disk, and the original closed plane section includes the full
physical circle and only that frontier inside the exterior. -/
theorem relativeBoundaryAnnulus_punctured_physical_slice
    (f : ClosedLoop PuncturedPlane) (hf : f.Simple) (hEss : basedClass f ≠ 1)
    (hOuter : ∀ p ∈ f.trace, 1 < ‖p.val‖)
    (V C : Set PuncturedPlane) (hV : IsOpen V) (hVConn : IsConnected V)
    (hAttach : closure V \ V = f.trace) (hC : IsClosed C)
    (hSide : ∀ p ∈ C, 1 ≤ ‖p.val‖) (hCInt : f.trace ⊆ interior C)
    (hPhysical : frontier C ∩ V = {p | ‖p.val‖ = 1}) :
    RelativeBoundaryAnnulus (V ∩ C) f.trace {p | ‖p.val‖ = 1} := by
  obtain ⟨D,hD₀,_⟩ := essential_punctured_loop_has_jordan_disk f hf hEss
  let K := range D.map
  let : CompactSpace ClosedDisk := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : ℂ) 1)
  have hKC : IsClosed K := (isCompact_range D.map.continuous).isClosed
  have hFront : frontier K = (Subtype.val : PuncturedPlane → ℂ) '' f.trace :=
    D.frontier_eq.trans (mapLoop_trace _ _)
  have hNest : closedBall (0 : ℂ) 1 ⊆ interior K := by
    have hCov : closedBall (0 : ℂ) 1 ⊆ interior K ∪ Kᶜ := by
      intro p hp
      by_cases h' : p ∈ interior K
      · exact Or.inl h'
      · right
        intro hpK
        have hpF : p ∈ frontier K := ⟨subset_closure hpK,h'⟩
        rw [hFront] at hpF
        obtain ⟨z,hz,rfl⟩ := hpF
        exact (not_lt_of_ge (mem_closedBall_zero_iff.mp hp)) (hOuter z hz)
    have hCase := (convex_closedBall (0 : ℂ) 1).isPreconnected.subset_or_subset isOpen_interior
      hKC.isOpen_compl (disjoint_compl_right.mono_left interior_subset) hCov
    exact hCase.resolve_right fun h => h (mem_closedBall_self (by norm_num)) (interior_subset hD₀)
  have hDiskRange : range physical_unit_disk.map = closedBall (0 : ℂ) 1 := Subtype.range_val
  have hDReg : closure (interior (range physical_unit_disk.map)) = range physical_unit_disk.map := by
    rw [hDiskRange, interior_closedBall _ one_ne_zero,closure_ball _ one_ne_zero]
  have hPhys0 : (0 : ℂ) ∈ interior (range physical_unit_disk.map) := by
    rw [hDiskRange,interior_closedBall _ one_ne_zero]
    exact mem_ball_self zero_lt_one
  obtain ⟨A,hA,hAF⟩ := annulus_in_puncture_of_nested_jordan_disks physical_unit_disk D
    hDReg hPhys0 (hDiskRange.symm ▸ hNest)
  let B := swapAnnulus A
  have hR : range B.map = (Subtype.val : PuncturedPlane → ℂ) ⁻¹'
      (K \ ball (0 : ℂ) 1) := by
    rw [swapAnnulus_range,hA,hDiskRange,interior_closedBall _ one_ne_zero]
  have hBC : RelativeBoundaryAnnulus (range B.map \ f.trace) f.trace physical_unit_loop.trace :=
    relativeBoundaryAnnulus_of_AnnulusBetween B
  have hU₁ : ∀ p ∈ physical_unit_loop.trace, p ∈ frontier C ∩ V := by rw [hPhysical,physical_unit_trace]; exact fun _ h => h
  have hVDis : Disjoint V f.trace := by
    rw [←hAttach]
    exact disjoint_left.mpr fun _ h hm => hm.2 h
  have hVCap : V ⊆ (Subtype.val : PuncturedPlane → ℂ) ⁻¹' interior K := by
    have hCover : V ⊆ (Subtype.val : PuncturedPlane → ℂ) ⁻¹' interior K ∪
        (Subtype.val : PuncturedPlane → ℂ) ⁻¹' Kᶜ := by
      intro p hp
      by_cases h : p.val ∈ interior K
      · exact Or.inl h
      · refine Or.inr fun hpK => ?_
        have hpF : p.val ∈ frontier K := ⟨subset_closure hpK,h⟩
        rw [hFront] at hpF
        obtain ⟨r,hr,he⟩ := hpF
        exact disjoint_left.mp hVDis hp (Subtype.ext he ▸ hr)
    have hChoice := hVConn.isPreconnected.subset_or_subset
      (isOpen_interior.preimage continuous_subtype_val) (hKC.isOpen_compl.preimage continuous_subtype_val)
      (Disjoint.preimage _ (disjoint_compl_right.mono_left interior_subset)) hCover
    apply hChoice.resolve_right
    intro h
    let z := physical_unit_loop.map 0
    have hz : z ∈ physical_unit_loop.trace := mem_range_self 0
    have hNorm : z ∈ {p : PuncturedPlane | ‖p.val‖ = 1} := physical_unit_trace ▸ hz
    exact h (hU₁ z hz).2 (interior_subset (hNest
      (mem_closedBall_zero_iff.mpr (le_of_eq (show ‖z.val‖ = 1 from hNorm)))))
  let T := range B.map \ f.trace
  have hTPre : IsPreconnected T := by
    obtain ⟨M,hM,_⟩ := hBC
    let : ContractibleSpace I := (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0,by simp⟩
    let : PathConnectedSpace LoopCircle :=
      (show Surjective (Quot.mk loopCircleEndpoint) from Quot.exists_rep).pathConnectedSpace continuous_quot_mk
    have hPos : IsPreconnected {z : LoopCircle × I | 0 < z.2.val} := by
      have he : {z : LoopCircle × I | 0 < z.2.val} = univ ×ˢ Ioi (0 : I) := by ext z; simp
      rw [he]
      exact isPreconnected_univ.prod isPreconnected_Ioi
    change IsPreconnected (range B.map \ f.trace)
    rw [←hM]
    exact hPos.image _ (continuous_subtype_val.comp M.continuous).continuousOn
  have hT1 : ∀ p ∈ physical_unit_loop.trace, p ∈ T := by
    intro p hp
    have hpS : p ∈ physical_unit_loop.trace := hp
    rw [physical_unit_trace] at hpS
    have hpN : ‖p.val‖ = 1 := hpS
    refine ⟨?_,fun h => (ne_of_gt (hOuter p h)) hpN⟩
    rw [hR]
    exact ⟨interior_subset (hNest (mem_closedBall_zero_iff.mpr hpN.le)),
      fun h => (not_lt_of_ge hpN.ge) (mem_ball_zero_iff.mp h)⟩
  have hTV : T ⊆ V := by
    have hCover : T ⊆ V ∪ (closure V)ᶜ := by
      intro p hp
      by_cases h : p ∈ V
      · exact Or.inl h
      · exact Or.inr (fun hCl => hp.2 (hAttach ▸ ⟨hCl,h⟩))
    apply (hTPre.subset_or_subset hV isClosed_closure.isOpen_compl
      (disjoint_compl_right.mono_left subset_closure) hCover).resolve_right
    intro h
    let z := physical_unit_loop.map 0
    have hz : z ∈ physical_unit_loop.trace := mem_range_self 0
    exact h (hT1 z hz) (subset_closure (hU₁ z hz).2)
  have hTC : T ⊆ C := by
    let R := interior (range B.map)
    have hRC : R ⊆ V := by
      intro p hp
      apply hTV
      refine ⟨interior_subset hp,?_⟩
      intro hf'
      have hh : frontier (range B.map) = f.trace ∪ physical_unit_loop.trace := by
        rw [swapAnnulus_range,hAF,union_comm]
      exact (show p ∈ frontier (range B.map) from hh.symm ▸ Or.inl hf').2 hp
    have hAvoid : Disjoint R (frontier C) := by
      apply disjoint_left.mpr
      intro p hp hP
      have hUnit := hPhysical ▸ (show p ∈ frontier C ∩ V from ⟨hP,hRC hp⟩)
      have hBFront : frontier (range B.map) = f.trace ∪ physical_unit_loop.trace := by
        rw [swapAnnulus_range,hAF,union_comm]
      exact (show p ∈ frontier (range B.map) from hBFront.symm ▸
        Or.inr (physical_unit_trace.symm ▸ hUnit)).2 hp
    have hBFront : frontier (range B.map) = f.trace ∪ physical_unit_loop.trace := by
      rw [swapAnnulus_range,hAF,union_comm]
    have hCl : IsClosed (range B.map) := (isCompact_range B.map.continuous).isClosed
    have hEnd₀ : range (fun t => B.map (t,0)) = f.trace := by
      rw [←circleMap_range f]
      exact congrArg range (funext B.boundary_zero)
    have hEnd₁ : range (fun t => B.map (t,1)) = physical_unit_loop.trace := by
      rw [←circleMap_range physical_unit_loop]
      have he : (fun t => B.map (t,1)) = physical_unit_loop.circleMap ∘ B.endReparam :=
        funext B.boundary_one
      rw [he,B.endReparam.surjective.range_comp]
    let S : Set (LoopCircle × I) := {p | p.2 ≠ 0 ∧ p.2 ≠ 1}
    have hRmodel : R = B.map '' S := by
      ext p
      constructor
      · intro hp
        obtain ⟨q,rfl⟩ := (interior_subset hp : p ∈ range B.map)
        refine ⟨q,⟨?_,?_⟩,rfl⟩
        · intro he
          have hQ : (q.1,0) = q := Prod.ext rfl he.symm
          have hb : B.map q ∈ f.trace := hEnd₀ ▸ (show B.map q ∈ range (fun t => B.map (t,0)) from
            ⟨q.1,congrArg B.map hQ⟩)
          exact (show B.map q ∈ frontier (range B.map) from hBFront.symm ▸ Or.inl hb).2 hp
        · intro he
          have hQ : (q.1,1) = q := Prod.ext rfl he.symm
          have hb : B.map q ∈ physical_unit_loop.trace := hEnd₁ ▸
            (show B.map q ∈ range (fun t => B.map (t,1)) from ⟨q.1,congrArg B.map hQ⟩)
          exact (show B.map q ∈ frontier (range B.map) from hBFront.symm ▸ Or.inr hb).2 hp
      · rintro ⟨q,hq,rfl⟩
        by_contra hn
        have hF : B.map q ∈ frontier (range B.map) := ⟨subset_closure (mem_range_self q),hn⟩
        rcases hBFront ▸ hF with hf' | hg'
        · have he : B.map q ∈ range (fun t => B.map (t,0)) := hEnd₀.symm ▸ hf'
          obtain ⟨t,ht⟩ := he
          exact hq.1 (congrArg Prod.snd (B.injective ht)).symm
        · have he : B.map q ∈ range (fun t => B.map (t,1)) := hEnd₁.symm ▸ hg'
          obtain ⟨t,ht⟩ := he
          exact hq.2 (congrArg Prod.snd (B.injective ht)).symm
    have hS : S = univ ×ˢ Ioo (0 : I) 1 := by
      ext q
      change (q.2 ≠ 0 ∧ q.2 ≠ 1) ↔ True ∧ (0 < q.2 ∧ q.2 < 1)
      simp only [true_and]
      exact ⟨fun h => ⟨lt_of_le_of_ne q.2.property.1 h.1.symm,lt_of_le_of_ne q.2.property.2 h.2⟩,
        fun h => ⟨(ne_of_gt h.1),ne_of_lt h.2⟩⟩
    let : ContractibleSpace I := (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0,by simp⟩
    let : PathConnectedSpace LoopCircle :=
      (show Surjective (Quot.mk loopCircleEndpoint) from Quot.exists_rep).pathConnectedSpace continuous_quot_mk
    have hRPre : IsPreconnected R := by
      rw [hRmodel,hS]
      exact (isPreconnected_univ.prod isPreconnected_Ioo).image _ B.map.continuous.continuousOn
    have hDens : closure S = univ := by
      rw [hS,closure_prod_eq,closure_univ]
      have hSI : (Subtype.val : I → ℝ) '' Ioo (0 : I) 1 = Ioo (0 : ℝ) 1 := by
        ext t
        constructor
        · rintro ⟨q,hq,rfl⟩
          exact hq
        · intro ht
          let q : I := ⟨t,ht.1.le,ht.2.le⟩
          exact ⟨q,ht,rfl⟩
      have hCI : closure (Ioo (0 : I) 1) = univ := by
        rw [IsEmbedding.subtypeVal.closure_eq_preimage_closure_image,hSI,closure_Ioo (by norm_num)]
        exact eq_univ_of_forall fun a => a.property
      rw [hCI,univ_prod_univ]
    have hClR : range B.map ⊆ closure R := by
      rw [hRmodel,←image_univ,←hDens]
      exact image_closure_subset_closure_image B.map.continuous
    have hRInt : R ⊆ interior C := by
      have hSplit : R ⊆ interior C ∪ Cᶜ := by
        intro a ha
        by_cases h : a ∈ interior C
        · exact Or.inl h
        · exact Or.inr fun haC => disjoint_left.mp hAvoid ha ⟨subset_closure haC,h⟩
      apply (hRPre.subset_or_subset isOpen_interior hC.isOpen_compl
        (disjoint_compl_right.mono_left interior_subset) hSplit).resolve_right
      intro h
      have hPt : f.map 0 ∈ f.trace := mem_range_self 0
      have hAt : f.map 0 ∈ range B.map := by
        have hh := (le_of_eq hEnd₀.symm) hPt
        obtain ⟨s,hs⟩ := hh
        exact ⟨(s,0),hs⟩
      obtain ⟨a,ha,haR⟩ := mem_closure_iff.mp (hClR hAt) _ isOpen_interior (hCInt hPt)
      exact h haR (interior_subset ha)
    intro a ha
    by_cases h : a ∈ R
    · exact interior_subset (hRInt h)
    · have hF : a ∈ frontier (range B.map) := ⟨subset_closure ha.1,h⟩
      have hUnit : a ∈ physical_unit_loop.trace :=
        (show a ∈ f.trace ∪ physical_unit_loop.trace from hBFront ▸ hF).resolve_left ha.2
      exact hC.frontier_subset (hU₁ a hUnit).1
  have hEq : V ∩ C = T := by
    apply le_antisymm _ (subset_inter hTV hTC)
    intro p hp
    refine ⟨?_,fun h => disjoint_left.mp hVDis hp.1 h⟩
    rw [hR]
    exact ⟨interior_subset (hVCap hp.1),fun h => not_lt_of_ge (hSide p hp.2) (mem_ball_zero_iff.mp h)⟩
  rw [hEq,←physical_unit_trace]
  exact hBC

end WP.V5.Stage1.SupportRelativeCandidate
