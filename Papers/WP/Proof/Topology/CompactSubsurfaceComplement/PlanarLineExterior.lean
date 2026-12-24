import Papers.WP.Proof.Topology.CompactSubsurfaceComplement.ConnectedRegionSides
import Papers.WP.Proof.Geometry.FinitelyGeneratedCore.ProperLineStraightening
import Mathlib.Analysis.Convex.Topology

/-! A proper isolated frontier line of the original regular region cuts
out the entire unoccupied half-plane, with its literal attachment. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Function Topology Metric

namespace WP.V5.Stage1.SupportRelativeCandidate

private theorem closure_standard_lower_halfplane :
    closure ((univ : Set ℝ) ×ˢ Iio (0 : ℝ)) =
      (univ ×ˢ Iio (0 : ℝ)) ∪ (univ ×ˢ ({0} : Set ℝ)) := by
  rw [closure_prod_eq, closure_univ, closure_Iio, ← prod_union]
  congr 1
  ext t
  change t ≤ (0 : ℝ) ↔ t < 0 ∨ t = 0
  exact le_iff_lt_or_eq

private theorem closure_standard_upper_halfplane :
    closure ((univ : Set ℝ) ×ˢ Ioi (0 : ℝ)) =
      (univ ×ˢ Ioi (0 : ℝ)) ∪ (univ ×ˢ ({0} : Set ℝ)) := by
  rw [closure_prod_eq, closure_univ, closure_Ioi, ← prod_union]
  congr 1
  ext t
  change (0 : ℝ) ≤ t ↔ 0 < t ∨ t = 0
  exact ⟨fun h => (lt_or_eq_of_le h).imp id Eq.symm,
    fun h => h.elim le_of_lt (fun he => he.symm.le)⟩

/-- A proper embedded line isolated in the frontier of a connected
regular closed planar region determines a unique whole half-plane
component of the actual complement along that line. -/
theorem exists_actual_relative_line_exterior {X : Type} [TopologicalSpace X]
    (chart : (ℝ × ℝ) ≃ₜ X) {W : Set X} (hReg : closure (interior W) = W)
    (hConn : IsPreconnected W) (f : ℝ → X) (hf : IsClosedEmbedding f)
    (hFront : range f ⊆ frontier W)
    (hIsol : ∀ p ∈ range f, ∃ U : Set X, IsOpen U ∧ p ∈ U ∧ U ∩ frontier W ⊆ range f) :
    ∃ z ∈ Wᶜ, let V := connectedComponentIn Wᶜ z
      closure V \ V = range f ∧ IsOpen V ∧ IsPreconnected V ∧
      (∀ F : X ≃ₜ X, F '' W = W → F '' range f = range f → F '' V = V) ∧
      ∀ p ∈ range f, ∃ O : Set X, IsOpen O ∧ p ∈ O ∧ O \ W ⊆ V := by
  let L := range f
  have hW : IsClosed W := hReg ▸ isClosed_closure
  have hLW : L ⊆ W := fun _ h => hW.frontier_subset (hFront h)
  have hPoint : (interior W).Nonempty := by
    by_contra h
    have hE := not_nonempty_iff_eq_empty.mp h
    have hm : f 0 ∈ closure (interior W) := hReg.symm ▸ hLW (mem_range_self 0)
    simpa only [hE, closure_empty, mem_empty_iff_false] using hm
  obtain ⟨w,hw⟩ := hPoint
  have hwL : w ∉ L := fun h => (hFront h).2 hw
  let j := Complex.equivRealProdCLM.toHomeomorph
  let g := j.symm ∘ chart.symm ∘ f
  have hg : IsClosedEmbedding g := j.symm.isClosedEmbedding.comp
    (chart.symm.isClosedEmbedding.comp hf)
  have hwG : j.symm (chart.symm w) ∉ range g := by
    rintro ⟨t,ht⟩
    exact hwL ⟨t,chart.symm.injective (j.symm.injective ht)⟩
  obtain ⟨E,hE⟩ := WP.V5.Stage1.FGCore.proper_line_plane_straightening g hg _ hwG
  let e := j.symm.trans (E.trans (j.trans chart))
  have he (t : ℝ) : e (t,0) = f t := by
    change chart (j (E (j.symm (t,0)))) = f t
    have ht : j.symm (t,0) = (t : ℂ) := j.injective (by rfl)
    rw [ht,hE]
    change chart (j (j.symm (chart.symm (f t)))) = f t
    simp
  let A₀ : Set (ℝ × ℝ) := univ ×ˢ Iio 0
  let B₀ : Set (ℝ × ℝ) := univ ×ˢ Ioi 0
  let L₀ : Set (ℝ × ℝ) := univ ×ˢ {0}
  let A := e '' A₀
  let B := e '' B₀
  have hL : e '' L₀ = L := by
    ext p
    constructor
    · rintro ⟨⟨t,r⟩,hr,rfl⟩
      have hr' : r = 0 := hr.2
      rw [hr',he]
      exact mem_range_self t
    · rintro ⟨t,rfl⟩
      exact ⟨(t,0),⟨mem_univ _,rfl⟩,he t⟩
  have hA : IsOpen A := e.isOpenMap _ (isOpen_univ.prod isOpen_Iio)
  have hB : IsOpen B := e.isOpenMap _ (isOpen_univ.prod isOpen_Ioi)
  have hAB : Disjoint A B := by
    rw [disjoint_iff_inter_eq_empty,←image_inter e.injective]
    apply Set.image_eq_empty.mpr
    apply disjoint_iff_inter_eq_empty.mp
    exact disjoint_left.mpr fun p h₁ h₂ =>
      not_lt_of_gt (show p.2 < (0 : ℝ) from h₁.2) (show 0 < p.2 from h₂.2)
  have hPart : A ∪ B = Lᶜ := by
    change e '' A₀ ∪ e '' B₀ = _
    rw [←image_union,←hL,←e.image_compl]
    congr 1
    ext p
    simp only [A₀, B₀, L₀, mem_union, mem_prod, mem_univ, true_and, mem_Iio, mem_Ioi, mem_compl_iff,
      mem_singleton_iff]
    exact ⟨fun h => h.elim ne_of_lt (Ne.symm ∘ ne_of_lt),lt_or_gt_of_ne⟩
  have hClA : closure A = A ∪ L := by
    rw [←e.image_closure,show closure A₀ = A₀ ∪ L₀ from closure_standard_lower_halfplane,
      image_union,hL]
  have hClB : closure B = B ∪ L := by
    rw [←e.image_closure,show closure B₀ = B₀ ∪ L₀ from closure_standard_upper_halfplane,
      image_union,hL]
  have hCover : (A ∪ L) ∪ B = univ := by
    apply eq_univ_of_forall
    intro a
    by_cases ha : a ∈ L
    · exact Or.inl (Or.inr ha)
    · have hb : a ∈ A ∪ B := hPart.symm ▸ (show a ∈ Lᶜ from ha)
      exact hb.imp Or.inl id
  have hLocal : ∀ p ∈ L, ∃ V : Set X, IsOpen V ∧ p ∈ V ∧
      ((V ∩ A ⊆ W ∧ Disjoint (V ∩ B) W) ∨ (V ∩ B ⊆ W ∧ Disjoint (V ∩ A) W)) := by
    intro p hp
    obtain ⟨U,hU,hpU,hUF⟩ := hIsol p hp
    have hmem : e.symm p ∈ e ⁻¹' U := by simpa only [mem_preimage,e.apply_symm_apply] using hpU
    obtain ⟨r,hr,hR⟩ := Metric.isOpen_iff.mp (hU.preimage e.continuous) (e.symm p) hmem
    let O := ball (e.symm p) r
    let V := e '' O
    have hV : IsOpen V := e.isOpenMap _ isOpen_ball
    have hpV : p ∈ V := ⟨e.symm p,mem_ball_self hr,e.apply_symm_apply p⟩
    have hVF : V ∩ frontier W ⊆ L :=
      (inter_subset_inter_left _ (image_subset_iff.mpr hR)).trans hUF
    have hAC : IsPreconnected (V ∩ A) := by
      change IsPreconnected (e '' O ∩ e '' A₀)
      rw [←image_inter e.injective]
      exact ((convex_ball _ _).inter (convex_univ.prod (convex_Iio _))).isPreconnected.image
        e e.continuous.continuousOn
    have hBC : IsPreconnected (V ∩ B) := by
      change IsPreconnected (e '' O ∩ e '' B₀)
      rw [←image_inter e.injective]
      exact ((convex_ball _ _).inter (convex_univ.prod (convex_Ioi _))).isPreconnected.image
        e e.continuous.continuousOn
    exact ⟨V,hV,hpV,regular_region_local_one_side hReg hFront hPart hV hpV hp hVF hAC hBC⟩
  have hD := connected_region_occupies_one_side hConn (isConnected_range hf.continuous)
    hLW hA hB hAB (by rw [hClA]; exact subset_union_right) (hCover.symm ▸ subset_univ _) hLocal
  have hAPre : IsPreconnected A :=
    (convex_univ.prod (convex_Iio _)).isPreconnected.image e e.continuous.continuousOn
  have hBPre : IsPreconnected B :=
    (convex_univ.prod (convex_Ioi _)).isPreconnected.image e e.continuous.continuousOn
  have hUnique {R S : Set X} (hR : IsPreconnected R) (hSPre : IsPreconnected S) (hRO : IsOpen R) (hSO : IsOpen S)
      (hDis : Disjoint R S) (hSides : R ∪ S = Lᶜ) (hRN : R.Nonempty)
      (hRW : Disjoint R W) (hSW : (S ∩ W).Nonempty)
      (F : X ≃ₜ X) (hFW : F '' W = W) (hFL : F '' L = L) : F '' R = R := by
    obtain ⟨a,ha⟩ := hRN
    have hRComp (b : X) (hb : b ∈ R) : connectedComponentIn Lᶜ b = R := by
      have hR' : R ⊆ Lᶜ := hSides ▸ subset_union_left
      apply le_antisymm _ (hR.subset_connectedComponentIn hb hR')
      have hCc : connectedComponentIn Lᶜ b ⊆ R ∪ S := by
        rw [hSides]
        exact connectedComponentIn_subset _ _
      have hAlt := isPreconnected_connectedComponentIn.subset_or_subset hRO hSO hDis hCc
      exact hAlt.resolve_right fun h => disjoint_left.mp hDis hb (h (mem_connectedComponentIn (hR' hb)))
    have hImage : F '' R = connectedComponentIn Lᶜ (F a) := by
      rw [←hRComp a ha,F.image_connectedComponentIn (hSides ▸ (Or.inl ha : a ∈ R ∪ S)),
        F.image_compl,hFL]
    have hDF : Disjoint (F '' R) W := by
      rw [←hFW]
      exact hRW.image F.injective.injOn (subset_univ _) (subset_univ _)
    have hCov : (F a) ∈ R ∪ S := by
      rw [hSides,←hFL,←F.image_compl]
      exact mem_image_of_mem F (hSides ▸ (Or.inl ha : a ∈ R ∪ S))
    rcases hCov with haR | haS
    · exact hImage.trans (hRComp (F a) haR)
    · obtain ⟨b,hbS,hbW⟩ := hSW
      have hbC := hSPre.subset_connectedComponentIn haS (hSides ▸ subset_union_right) hbS
      exact (disjoint_left.mp hDF (hImage.symm ▸ hbC) hbW).elim
  have hNear {R S : Set X} (hSides : R ∪ S = Lᶜ) (hClosure : closure R = R ∪ L)
      (hFree : Disjoint R W)
      (hSide : ∀ p ∈ L, ∃ O : Set X, IsOpen O ∧ p ∈ O ∧
        ((O ∩ R ⊆ W ∧ Disjoint (O ∩ S) W) ∨ (O ∩ S ⊆ W ∧ Disjoint (O ∩ R) W))) :
      ∀ p ∈ L, ∃ O : Set X, IsOpen O ∧ p ∈ O ∧ O \ W ⊆ R := by
    intro p hp
    obtain ⟨O,hO,hpO,hLoc⟩ := hSide p hp
    have hpCl : p ∈ closure R := hClosure.symm ▸ (Or.inr hp : p ∈ R ∪ L)
    have hOcc : O ∩ S ⊆ W := (hLoc.resolve_left fun h => by
      obtain ⟨a,haO,haR⟩ := mem_closure_iff.mp hpCl O hO hpO
      exact disjoint_left.mp hFree haR (h.1 ⟨haO,haR⟩)).1
    refine ⟨O,hO,hpO,?_⟩
    intro b hb
    have hbL : b ∈ Lᶜ := fun h => hb.2 (hLW h)
    have hbRS : b ∈ R ∪ S := hSides.symm ▸ hbL
    exact hbRS.resolve_right fun h => hb.2 (hOcc ⟨hb.1,h⟩)
  rcases hD with hFree | hFree
  · let a := e (0,-1)
    have ha : a ∈ A := mem_image_of_mem e ⟨mem_univ _,by norm_num⟩
    have hC := connectedComponentIn_compl_eq_unoccupied_side hLW hB hA hAB.symm
      ((union_comm _ _).trans hPart) hAPre ha hFree hClA
    have hHit : (B ∩ W).Nonempty := by
      refine ⟨w,?_,interior_subset hw⟩
      have hwAB : w ∈ A ∪ B := hPart.symm ▸ (show w ∈ Lᶜ from hwL)
      exact hwAB.resolve_left fun h => disjoint_left.mp hFree h (interior_subset hw)
    exact ⟨a,disjoint_left.mp hFree ha,hC.2,hC.1.symm ▸ hA,hC.1.symm ▸ hAPre,
      hC.1.symm ▸ hUnique hAPre hBPre hA hB hAB hPart ⟨a,ha⟩ hFree hHit,
      hC.1.symm ▸ hNear hPart hClA hFree hLocal⟩
  · let b := e (0,1)
    have hb : b ∈ B := mem_image_of_mem e ⟨mem_univ _,by norm_num⟩
    have hC := connectedComponentIn_compl_eq_unoccupied_side hLW hA hB hAB hPart hBPre hb hFree hClB
    have hHit : (A ∩ W).Nonempty := by
      refine ⟨w,?_,interior_subset hw⟩
      have hwAB : w ∈ A ∪ B := hPart.symm ▸ (show w ∈ Lᶜ from hwL)
      exact hwAB.resolve_right fun h => disjoint_left.mp hFree h (interior_subset hw)
    have hPart' : B ∪ A = Lᶜ := (union_comm _ _).trans hPart
    have hLocal' (p : X) (hp : p ∈ L) : ∃ O : Set X, IsOpen O ∧ p ∈ O ∧
        ((O ∩ B ⊆ W ∧ Disjoint (O ∩ A) W) ∨ (O ∩ A ⊆ W ∧ Disjoint (O ∩ B) W)) := by
      obtain ⟨O,hO,hpO,hSides⟩ := hLocal p hp
      exact ⟨O,hO,hpO,hSides.symm⟩
    exact ⟨b,disjoint_left.mp hFree hb,hC.2,hC.1.symm ▸ hB,hC.1.symm ▸ hBPre,
      hC.1.symm ▸ hUnique hBPre hAPre hB hA hAB.symm hPart' ⟨b,hb⟩ hFree hHit,
      hC.1.symm ▸ hNear hPart' hClB hFree hLocal'⟩

end WP.V5.Stage1.SupportRelativeCandidate
