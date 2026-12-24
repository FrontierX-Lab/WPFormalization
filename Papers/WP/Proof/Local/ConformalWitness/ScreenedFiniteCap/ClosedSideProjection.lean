import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.FiniteSideUniqueness
import Papers.WP.Proof.Geometry.ActualFiniteCutBoundaryCatalog

/-! Separating sides retain their actual boundary in the covering
description. The deck identifications on their closed lifts come from
the genuine side stabilizer. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 500000

open Set Metric Filter Topology
open scoped UpperHalfPlane MatrixGroups Pointwise

namespace WP.V5.Local.ConformalWitness.ScreenedFiniteCap

open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.PrimitiveAxisBridge
open WP.Geometry.HyperbolicModel.FiniteCut WP.Geometry.HyperbolicModel.Axial.CyclicCoordinates

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

/-- Connected downstairs germs identify boundary lifts exactly by the
same deck stabilizer as the open component. -/
theorem closed_lift_projection_fiber
    (S : Set (OrbitSurface Γ)) (x : ℍ) (hx : OrbitSurface.projection Γ x ∈ S)
    (hSlice : ∀ q ∈ closure S, ∀ V₀ ∈ 𝓝 q,
      ∃ V ∈ 𝓝 q, V ⊆ V₀ ∧ IsPreconnected (S ∩ V))
    (u v : ℍ) (hu : u ∈ closure (connectedComponentIn (OrbitSurface.projection Γ ⁻¹' S) x))
    (hv : v ∈ closure (connectedComponentIn (OrbitSurface.projection Γ ⁻¹' S) x)) :
    OrbitSurface.projection Γ u = OrbitSurface.projection Γ v ↔
      ∃ d : Γ, d • connectedComponentIn (OrbitSurface.projection Γ ⁻¹' S) x =
        connectedComponentIn (OrbitSurface.projection Γ ⁻¹' S) x ∧ d • u = v := by
  let π := OrbitSurface.projection Γ
  let E := π ⁻¹' S
  let C := connectedComponentIn E x
  constructor
  · intro hp
    obtain ⟨d, hd⟩ := (OrbitSurface.projection_eq_iff Γ u v).mp hp
    refine ⟨d, ?_, hd⟩
    let A := (fun w : ℍ => d • w) '' C
    have hCE : C ⊆ E := connectedComponentIn_subset _ _
    have hDeck (a : Γ) (z : ℍ) : π (a • z) = π z := OrbitSurface.projection_smul Γ a z
    have hAE : A ⊆ E := by
      rintro _ ⟨y, hy, rfl⟩
      change π (d • y) ∈ S
      rw [hDeck]
      exact hCE hy
    have hvA : v ∈ closure A := hd ▸
      mem_closure_image (isometry_smul ℍ (d : SL(2, ℝ))).continuous.continuousAt hu
    have hvπ : π v ∈ closure S :=
      closure_mono (image_subset_iff.mpr hCE)
        (mem_closure_image (OrbitSurface.continuous_projection Γ).continuousAt hv)
    obtain ⟨r, hr, hiso⟩ := OrbitSurface.exists_ball_projection_isometry Γ v
    let N := ball v r
    let f : N → OrbitSurface Γ := fun w => π w.val
    have hN : IsOpen (π '' N) :=
      (OrbitSurface.isOpenQuotientMap_projection Γ).isOpenMap _ isOpen_ball
    obtain ⟨V, hV, hVN, hConn⟩ := hSlice (π v) hvπ (π '' N)
      (hN.mem_nhds (mem_image_of_mem _ (mem_ball_self hr)))
    have hCont : Continuous π := OrbitSurface.continuous_projection Γ
    have hU : N ∩ π ⁻¹' V ∈ 𝓝 v :=
      inter_mem (ball_mem_nhds v hr) (hCont.continuousAt.preimage_mem_nhds hV)
    obtain ⟨y, hy, hyC⟩ := mem_closure_iff_nhds.mp hv _ hU
    obtain ⟨w, hw, hwA⟩ := mem_closure_iff_nhds.mp hvA _ hU
    have himage : S ∩ V ⊆ range f := by
      rintro q ⟨_, hq⟩
      obtain ⟨s, hs, rfl⟩ := hVN hq
      exact ⟨⟨s, hs⟩, rfl⟩
    have hOpen : IsOpenMap f :=
      (OrbitSurface.isOpenQuotientMap_projection Γ).isOpenMap.comp isOpen_ball.isOpenMap_subtype_val
    have hL : IsPreconnected (Subtype.val '' (f ⁻¹' (S ∩ V))) :=
      (hConn.preimage_of_isOpenMap hiso.injective hOpen himage).image _ continuous_subtype_val.continuousOn
    have hyL : y ∈ Subtype.val '' (f ⁻¹' (S ∩ V)) := ⟨⟨y, hy.1⟩, ⟨hCE hyC, hy.2⟩, rfl⟩
    have hwL : w ∈ Subtype.val '' (f ⁻¹' (S ∩ V)) := ⟨⟨w, hw.1⟩, ⟨hAE hwA, hw.2⟩, rfl⟩
    have hLE : Subtype.val '' (f ⁻¹' (S ∩ V)) ⊆ E := by
      rintro _ ⟨z, hz, rfl⟩
      exact hz.1
    have hwC : w ∈ C := by
      change y ∈ connectedComponentIn E x at hyC
      change w ∈ connectedComponentIn E x
      rw [connectedComponentIn_eq hyC]
      exact hL.subset_connectedComponentIn hyL hLE hwL
    have hAconn : IsPreconnected A := isPreconnected_connectedComponentIn.image _
      (isometry_smul ℍ (d : SL(2, ℝ))).continuous.continuousOn
    have hAC : A ⊆ C := by
      change A ⊆ connectedComponentIn E x
      rw [connectedComponentIn_eq hwC]
      exact hAconn.subset_connectedComponentIn hwA hAE
    let e : ℍ ≃ₜ ℍ := Homeomorph.smul d
    have hIE : e '' E = E := by
      ext z
      constructor
      · rintro ⟨y, hyE, rfl⟩
        change π (d • y) ∈ S
        rwa [hDeck]
      · intro hz
        refine ⟨d⁻¹ • z, ?_, ?_⟩
        · change π (d⁻¹ • z) ∈ S
          rwa [hDeck]
        · change d • (d⁻¹ • z) = z
          exact smul_inv_smul d z
    have hAEq := e.image_connectedComponentIn (show x ∈ E from hx)
    rw [hIE] at hAEq
    change A = connectedComponentIn E (d • x) at hAEq
    change A = C
    rw [hAEq]
    exact (connectedComponentIn_eq (hAC (mem_image_of_mem _ (mem_connectedComponentIn hx)))).symm
  · rintro ⟨d, _, rfl⟩
    exact (OrbitSurface.projection_smul Γ d u).symm

omit [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] in
private theorem component_eq_preimage_component
    (T : Set (OrbitSurface Γ)) (x : ℍ) (hx : OrbitSurface.projection Γ x ∉ T) :
    connectedComponentIn (OrbitSurface.projection Γ ⁻¹' Tᶜ) x =
      connectedComponentIn (OrbitSurface.projection Γ ⁻¹'
        connectedComponentIn Tᶜ (OrbitSurface.projection Γ x)) x := by
  let π := OrbitSurface.projection Γ
  let C := connectedComponentIn (π ⁻¹' Tᶜ) x
  let S := connectedComponentIn Tᶜ (π x)
  have hxC : x ∈ C := mem_connectedComponentIn hx
  have hImg : π '' C ⊆ S := by
    have hConn : IsPreconnected (π '' C) :=
      isPreconnected_connectedComponentIn.image _ (OrbitSurface.continuous_projection Γ).continuousOn
    have hSub : π '' C ⊆ Tᶜ := by
      rintro _ ⟨w, hw, rfl⟩
      exact (connectedComponentIn_subset _ _ hw : w ∈ π ⁻¹' Tᶜ)
    exact hConn.subset_connectedComponentIn (mem_image_of_mem _ hxC) hSub
  exact Subset.antisymm
    (isPreconnected_connectedComponentIn.subset_connectedComponentIn hxC (image_subset_iff.mp hImg))
    (connectedComponentIn_mono x (preimage_mono (connectedComponentIn_subset _ _)))

/-- For an actual separating simple waist, projection fibres on the
closed lifted side are precisely the actual side deck fibres. -/
theorem separate_waist_closed_lift_projection_fiber
    (c : Classes.Primitive Γ)
    (hs : InjOn (OrbitSurface.projection Γ ∘ (Classes.representative Γ c).axis)
      (Ico 0 (Classes.length Γ c))) (x : ℍ) (y : OrbitSurface Γ)
    (hx : OrbitSurface.projection Γ x ∉ Classes.trace Γ c) (hy : y ∉ Classes.trace Γ c)
    (hne : connectedComponentIn (Classes.trace Γ c)ᶜ (OrbitSurface.projection Γ x) ≠
      connectedComponentIn (Classes.trace Γ c)ᶜ y)
    (u v : ℍ) (hu : u ∈ pieceDomain Γ {c} x) (hv : v ∈ pieceDomain Γ {c} x) :
    OrbitSurface.projection Γ u = OrbitSurface.projection Γ v ↔
      ∃ d ∈ pieceStabilizer Γ {c} x, d • u = v := by
  classical
  let π := OrbitSurface.projection Γ
  let T := Classes.trace Γ c
  let S := connectedComponentIn Tᶜ (π x)
  have hT : cutTrace Γ {c} = T := by ext q; simp [cutTrace, T]
  have hC : cutComponent Γ {c} x = connectedComponentIn (π ⁻¹' S) x := by
    change connectedComponentIn (π ⁻¹' (cutTrace Γ {c})ᶜ) x = _
    rw [hT]
    exact component_eq_preimage_component Γ T x hx
  have hK : IsCompact T := hT ▸ cutTrace_compact Γ {c}
  let : LocallyPathConnectedSpace ℍ := planeCoordinates.symm.locallyPathConnectedSpace
  let : LocallyPathConnectedSpace (OrbitSurface Γ) :=
    (OrbitSurface.isOpenQuotientMap_projection Γ).isQuotientMap.locallyPathConnectedSpace
  have hSO : IsOpen S := hK.isClosed.isOpen_compl.connectedComponentIn
  obtain ⟨_, ⟨hFront, hS⟩, _⟩ := actual_separating_waist_sides Γ c hs (π x) y hx hy hne
  have hSlice (q : OrbitSurface Γ) (hq : q ∈ closure S) (V₀ : Set (OrbitSurface Γ)) (hV : V₀ ∈ 𝓝 q) :
      ∃ V ∈ 𝓝 q, V ⊆ V₀ ∧ IsPreconnected (S ∩ V) := by
    by_cases hqS : q ∈ S
    · have hBasis := locallyConnectedSpace_iff_connected_basis.mp
        (inferInstance : LocallyConnectedSpace (OrbitSurface Γ)) q
      obtain ⟨V, ⟨hVN, hVQ⟩, hV₀⟩ := hBasis.mem_iff.mp
        (inter_mem (hSO.mem_nhds hqS) hV)
      change V ⊆ S ∩ V₀ at hV₀
      refine ⟨V, hVN, fun z hz => (hV₀ hz).2, ?_⟩
      rw [inter_eq_right.mpr (fun z hz => (hV₀ hz).1)]
      exact hVQ
    · have hqFront : q ∈ frontier S := by
        rw [hSO.frontier_eq]
        exact ⟨hq, hqS⟩
      have hFront' : frontier S = T := hFront
      have hqT : q ∈ T := Eq.mp (congrArg (fun A : Set (OrbitSurface Γ) => q ∈ A) hFront') hqFront
      exact hS q hqT V₀ hV
  have hu' : u ∈ closure (connectedComponentIn (π ⁻¹' S) x) := by
    rw [← hC]
    exact hu
  have hv' : v ∈ closure (connectedComponentIn (π ⁻¹' S) x) := by
    rw [← hC]
    exact hv
  have hFiber := closed_lift_projection_fiber Γ S x (mem_connectedComponentIn hx) hSlice u v hu' hv'
  rw [← hC] at hFiber
  exact hFiber

/-- The full physical frontier of a separating side is the orbit, under
the true side stabilizer, of any one of its actual waist lifts. -/
theorem separating_side_frontier_eq_stabilizer_orbit
    (c : Classes.Primitive Γ)
    (hs : InjOn (OrbitSurface.projection Γ ∘ (Classes.representative Γ c).axis)
      (Ico 0 (Classes.length Γ c))) (x : ℍ) (y : OrbitSurface Γ)
    (hx : OrbitSurface.projection Γ x ∉ Classes.trace Γ c) (hy : y ∉ Classes.trace Γ c)
    (hne : connectedComponentIn (Classes.trace Γ c)ᶜ (OrbitSurface.projection Γ x) ≠
      connectedComponentIn (Classes.trace Γ c)ᶜ y)
    (b : Γ) (hb : axisLift Γ c b ⊆ frontier (pieceDomain Γ {c} x)) :
    frontier (pieceDomain Γ {c} x) =
      ⋃ d : pieceStabilizer Γ {c} x, (fun z : ℍ => (d.val : Γ) • z) '' axisLift Γ c b := by
  classical
  let π := OrbitSurface.projection Γ
  let C := pieceDomain Γ {c} x
  have hC : IsClosed C := pieceDomain_closed Γ {c} x
  have hCut : cutTrace Γ {c} = Classes.trace Γ c := by ext q; simp [cutTrace]
  have hxU : x ∈ cutOpen Γ {c} := by
    change π x ∉ cutTrace Γ {c}
    rwa [hCut]
  have hFront : frontier C ⊆ upstairsCut Γ {c} :=
    pieceDomain_frontier_subset_cut Γ {c} x hxU
  apply Subset.antisymm
  · intro z hz
    have hzT : π z ∈ Classes.trace Γ c := by
      have hZ := hFront hz
      change π z ∈ cutTrace Γ {c} at hZ
      rwa [hCut] at hZ
    rw [← projection_axisLift Γ c b] at hzT
    obtain ⟨w, hw, he⟩ := hzT
    obtain ⟨d, hd, hdw⟩ := (separate_waist_closed_lift_projection_fiber Γ c hs x y hx hy hne w z
      (hC.frontier_subset (hb hw)) (hC.frontier_subset hz)).mp he
    exact mem_iUnion.mpr ⟨⟨d, hd⟩, w, hw, hdw⟩
  · intro z hz
    obtain ⟨d, w, hw, rfl⟩ := mem_iUnion.mp hz
    let e : ℍ ≃ₜ ℍ := Homeomorph.smul ((d.val : Γ) : SL(2, ℝ))
    have hInv : e '' C = C := by
      change e '' closure (cutComponent Γ {c} x) = _
      rw [e.image_closure]
      have he : e '' cutComponent Γ {c} x = cutComponent Γ {c} x := d.property
      rw [he]
      rfl
    have hEq : e '' frontier C = frontier C := by rw [e.image_frontier, hInv]
    exact hEq ▸ mem_image_of_mem e (hb hw)

/-- A subgroup containing the actual side stabilizer already recovers the
whole same lifted separating side from one genuine attached waist lift. -/
theorem separating_cut_lift_eq_in_subgroup
    (c : Classes.Primitive Γ)
    (hs : InjOn (OrbitSurface.projection Γ ∘ (Classes.representative Γ c).axis)
      (Ico 0 (Classes.length Γ c))) (x : ℍ) (y : OrbitSurface Γ)
    (hx : OrbitSurface.projection Γ x ∉ Classes.trace Γ c) (hy : y ∉ Classes.trace Γ c)
    (hne : connectedComponentIn (Classes.trace Γ c)ᶜ (OrbitSurface.projection Γ x) ≠
      connectedComponentIn (Classes.trace Γ c)ᶜ y)
    (b : Γ) (hb : axisLift Γ c b ⊆ frontier (pieceDomain Γ {c} x))
    (K : Subgroup SL(2, ℝ)) (hKΓ : K ≤ Γ) (hGK : pieceGroup Γ {c} x ≤ K) :
    cutComponent Γ {c} x = connectedComponentIn
      (⋃ d : K, (fun z : ℍ => (d : SL(2, ℝ)) • z) '' axisLift Γ c b)ᶜ x := by
  classical
  let L := ⋃ d : K, (fun z : ℍ => (d : SL(2, ℝ)) • z) '' axisLift Γ c b
  let A := cutComponent Γ {c} x
  let C := pieceDomain Γ {c} x
  let π := OrbitSurface.projection Γ
  have hCut : cutTrace Γ {c} = Classes.trace Γ c := by ext q; simp [cutTrace]
  have hxU : x ∈ cutOpen Γ {c} := by
    change π x ∉ cutTrace Γ {c}
    rwa [hCut]
  have hL : L ⊆ upstairsCut Γ {c} := by
    intro z hz
    obtain ⟨d, w, hw, rfl⟩ := mem_iUnion.mp hz
    let e : Γ := ⟨d, hKΓ d.property⟩
    change OrbitSurface.projection Γ (e • w) ∈ cutTrace Γ {c}
    rw [OrbitSurface.projection_smul, hCut, ← projection_axisLift Γ c b]
    exact mem_image_of_mem _ hw
  have hFront : frontier C ⊆ L := by
    have he := separating_side_frontier_eq_stabilizer_orbit Γ c hs x y hx hy hne b hb
    intro z hz
    have hz' := he ▸ hz
    obtain ⟨d, w, hw, rfl⟩ := mem_iUnion.mp hz'
    let e : K := ⟨((d.val : Γ) : SL(2, ℝ)), hGK (Subgroup.mem_map.mpr ⟨d.val, d.property, rfl⟩)⟩
    exact mem_iUnion.mpr ⟨e, w, hw, rfl⟩
  have hxA : x ∈ A := mem_cutComponent Γ {c} x hxU
  have hAC : A = interior C := (pieceDomain_interior_eq_component Γ {c} x hxU).symm
  have hO : IsOpen A := cutComponent_open Γ {c} x
  have hP : Lᶜ ⊆ A ∪ Cᶜ := by
    intro z hz
    by_cases hA : z ∈ A
    · exact Or.inl hA
    · right
      intro hC
      apply hz
      apply hFront
      exact ⟨subset_closure hC, fun hi => hA (hAC.symm ▸ hi)⟩
  have hD : Disjoint A Cᶜ := Set.disjoint_left.mpr fun _ ha hc => hc (subset_closure ha)
  have hCL : A ⊆ connectedComponentIn Lᶜ x :=
    connectedComponentIn_mono x (compl_subset_compl.mpr hL)
  have hLC : connectedComponentIn Lᶜ x ⊆ A :=
    isPreconnected_connectedComponentIn.subset_left_of_subset_union hO
      (pieceDomain_closed Γ {c} x).isOpen_compl hD
      ((connectedComponentIn_subset _ _).trans hP) ⟨x, hCL hxA, hxA⟩
  exact Subset.antisymm hCL hLC

end WP.V5.Local.ConformalWitness.ScreenedFiniteCap
