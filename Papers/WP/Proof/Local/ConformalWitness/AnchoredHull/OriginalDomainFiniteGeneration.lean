import Papers.WP.Proof.Local.ConformalWitness.AnchoredHull.OriginalDomainLift
import Papers.WP.Proof.Geometry.ActualNativeCyclicMetric.ComponentRegion

/-! Compact original domains with one-sided connected boundary slices
have finitely generated actual lift monodromy. The generators are exactly
the finite overlap transitions of a bounded union of genuine sheets. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false

open Set Metric Filter
open scoped UpperHalfPlane MatrixGroups Topology Pointwise

namespace WP.V5.Local.ConformalWitness.AnchoredHull

open WP.Geometry.HyperbolicModel
open WP.Geometry.HyperbolicModel.Axial.CyclicCoordinates
open WP.V5.Stage1.CyclicMetric

/-- Images of finite generating sets generate the actual subgroup image. -/
theorem subgroup_map_finite_generation
    {G G' : Type*} [Group G] [Group G'] (f : G →* G')
    (H : Subgroup G) (hH : H.FG) : (H.map f).FG := by
  obtain ⟨A,hA,hAf⟩ := (Subgroup.fg_iff H).mp hH
  apply (Subgroup.fg_iff (H.map f)).mpr
  refine ⟨f '' A,?_ ,hAf.image f⟩
  rw [← hA]
  apply le_antisymm
  · apply (Subgroup.closure_le _).mpr
    rintro _ ⟨a,ha,rfl⟩
    exact Subgroup.mem_map.mpr ⟨a,Subgroup.subset_closure ha,rfl⟩
  · apply Subgroup.map_le_iff_le_comap.mpr
    apply (Subgroup.closure_le _).mpr
    intro a ha
    exact Subgroup.subset_closure ⟨a,ha,rfl⟩

private theorem top_fg_of_connected_compact_translate_cover
    (G : Subgroup SL(2, ℝ)) [DiscreteTopology G]
    (C B K : Set ℍ) (hC : IsConnected C) (hInv : ∀ g : G, ∀ z ∈ C, g • z ∈ C)
    (hB : IsOpen B) (hBK : B ⊆ K) (hK : IsCompact K)
    (hCover : C ⊆ ⋃ g : G, (fun z : ℍ => g • z) '' B) : (⊤ : Subgroup G).FG := by
  let T : Set G := {g | (((fun z : ℍ => g • z) '' K) ∩ K).Nonempty}
  have hT : T.Finite := ProperlyDiscontinuousSMul.finite_disjoint_inter_image hK hK
  let H := Subgroup.closure T
  let U := ⋃ g : H, (fun z : ℍ => (g : G) • z) '' B
  let V := ⋃ g : {g : G // g ∉ H}, (fun z : ℍ => (g : G) • z) '' B
  have hU : IsOpen U :=
    isOpen_iUnion fun g : H => (Homeomorph.smul ((g : G) : SL(2, ℝ))).isOpenMap _ hB
  have hV : IsOpen V :=
    isOpen_iUnion fun g : {g : G // g ∉ H} => (Homeomorph.smul ((g : G) : SL(2, ℝ))).isOpenMap _ hB
  have hUV : Disjoint U V := by
    apply disjoint_left.mpr
    intro z hz hz'
    obtain ⟨g,⟨b,hb,hbz⟩⟩ := mem_iUnion.mp hz
    obtain ⟨g',⟨b',hb',hbz'⟩⟩ := mem_iUnion.mp hz'
    change (g : G) • b = z at hbz
    change (g' : G) • b' = z at hbz'
    let k := (g : G)⁻¹ * (g' : G)
    have hbRel : k • b' = b := by
      change ((g : G)⁻¹ * (g' : G)) • b' = b
      rw [mul_smul,hbz',← hbz,inv_smul_smul]
    have hk : k ∈ T := ⟨b,⟨b',hBK hb',hbRel⟩,hBK hb⟩
    have hgK : (g : G) * k ∈ H := H.mul_mem g.property (Subgroup.subset_closure hk)
    exact g'.property (by simpa [k] using hgK)
  have hCSub : C ⊆ U ∪ V := by
    intro z hz
    obtain ⟨g,hg⟩ := mem_iUnion.mp (hCover hz)
    by_cases ht : g ∈ H
    · exact Or.inl (mem_iUnion.mpr ⟨⟨g,ht⟩,hg⟩)
    · exact Or.inr (mem_iUnion.mpr ⟨⟨g,ht⟩,hg⟩)
  obtain ⟨z,hz⟩ := hC.nonempty
  obtain ⟨g,b,hb,hbz⟩ := mem_iUnion.mp (hCover hz)
  have hbC : b ∈ C := by
    have h := hInv g⁻¹ z hz
    rwa [← hbz,inv_smul_smul] at h
  have hbU : b ∈ U := mem_iUnion.mpr ⟨1,b,hb,one_smul G b⟩
  have hCU : C ⊆ U := hC.isPreconnected.subset_left_of_subset_union hU hV hUV hCSub ⟨b,hbC,hbU⟩
  have hTop : H = ⊤ := by
    apply top_unique
    intro g' _
    by_contra hn
    exact disjoint_left.mp hUV (hCU (hInv g' b hbC))
      (mem_iUnion.mpr ⟨⟨g',hn⟩,b,hb,rfl⟩)
  exact (Subgroup.fg_iff _).mpr ⟨T,hTop,hT⟩

private theorem exists_connected_downstairs_slice
    {X : Type*} [TopologicalSpace X] [LocallyConnectedSpace X]
    (Ω : Set X) (hΩ : IsOpen Ω)
    (hNear : ∀ p ∈ frontier Ω, ∀ V₀ ∈ 𝓝 p, ∃ V ∈ 𝓝 p, V ⊆ V₀ ∧ IsPreconnected (Ω ∩ V))
    (p : X) (hp : p ∈ closure Ω) (V₀ : Set X) (hV₀ : IsOpen V₀) (hpV : p ∈ V₀) :
    ∃ V ∈ 𝓝 p, V ⊆ V₀ ∧ IsPreconnected (Ω ∩ V) := by
  by_cases hpΩ : p ∈ Ω
  · let V := connectedComponentIn (Ω ∩ V₀) p
    have hV : IsOpen V := (hΩ.inter hV₀).connectedComponentIn
    have hpV' : p ∈ V := mem_connectedComponentIn ⟨hpΩ,hpV⟩
    have hSub : V ⊆ Ω ∩ V₀ := connectedComponentIn_subset _ _
    refine ⟨V,hV.mem_nhds hpV',hSub.trans inter_subset_right,?_⟩
    rw [inter_eq_right.mpr (hSub.trans inter_subset_left)]
    exact isPreconnected_connectedComponentIn
  · exact hNear p (hΩ.frontier_eq.symm ▸ ⟨hp,hpΩ⟩) V₀ (hV₀.mem_nhds hpV)

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
  (Ω : Set (OrbitSurface Γ)) [PathConnectedSpace Ω] (x : ℍ)

local notation "Q" => OrbitSurface Γ
local notation "π" => OrbitSurface.projection Γ
local notation "C" => connectedComponentIn (π ⁻¹' Ω) x
local notation "H" => componentGroup Γ Ω x

private theorem actual_original_domain_finite_sheet_neighborhoods
    (hΩ : IsOpen Ω) (hx : π x ∈ Ω)
    (hNear : ∀ p ∈ frontier Ω, ∀ V₀ ∈ 𝓝 p, ∃ V ∈ 𝓝 p, V ⊆ V₀ ∧ IsPreconnected (Ω ∩ V))
    (q : Q) (hq : q ∈ closure Ω) :
    ∃ (V : Set Q) (B K : Set ℍ), q ∈ V ∧ IsOpen V ∧ IsOpen B ∧ B ⊆ K ∧
      IsCompact K ∧ ∀ w ∈ C, π w ∈ V → ∃ (g : H) (v : ℍ), v ∈ B ∧ g • v = w := by
  let : LocallyPathConnectedSpace ℍ := planeCoordinates.symm.locallyPathConnectedSpace
  let : LocallyPathConnectedSpace Q :=
    (OrbitSurface.isOpenQuotientMap_projection Γ).isQuotientMap.locallyPathConnectedSpace
  obtain ⟨z,rfl⟩ := OrbitSurface.projection_surjective Γ q
  obtain ⟨r,hr,hIso⟩ := OrbitSurface.exists_ball_projection_isometry Γ z
  obtain ⟨V,hV,hVR,hConn⟩ := exists_connected_downstairs_slice Ω hΩ hNear (π z) hq
    (ball (π z) r) isOpen_ball (mem_ball_self hr)
  obtain ⟨s,hs,hSV⟩ := Metric.mem_nhds_iff.mp hV
  obtain ⟨q',hqV,hqΩ⟩ := mem_closure_iff_nhds.mp hq V hV
  have hLift (q' : Q) (hq' : q' ∈ V) : ∃ w ∈ ball z r, π w = q' := by
    have h := hVR hq'
    rwa [← OrbitSurface.image_ball_projection Γ z r] at h
  obtain ⟨a,ha,haProj⟩ := hLift q' hqV
  obtain ⟨a',ha',ha'Proj⟩ : q' ∈ π '' C :=
    (component_image_eq_region Γ Ω x hx).symm ▸ hqΩ
  obtain ⟨γ,hγ⟩ := (OrbitSurface.projection_eq_iff Γ a a').mp (haProj.trans ha'Proj.symm)
  let B := (fun w : ℍ => γ • w) '' ball z r
  let K := (fun w : ℍ => γ • w) '' closedBall z r
  let E := ball z r ∩ π ⁻¹' (Ω ∩ V)
  let E' := (fun w : ℍ => γ • w) '' E
  have hE : IsPreconnected E := preconnected_lift_in_ball Γ z r hIso (Ω ∩ V) hConn
    (inter_subset_right.trans hVR)
  have hE' : IsPreconnected E' := hE.image _
    (continuous_const_smul γ).continuousOn
  have haE : a ∈ E := ⟨ha,haProj.symm ▸ hqΩ,haProj.symm ▸ hqV⟩
  have ha'E : a' ∈ E' := ⟨a,haE,hγ⟩
  have hE'Ω : E' ⊆ π ⁻¹' Ω := by
    rintro y ⟨w,hw,rfl⟩
    change π (γ • w) ∈ Ω
    rw [OrbitSurface.projection_smul]
    exact hw.2.1
  have hE'C : E' ⊆ C := (hE'.subset_connectedComponentIn ha'E hE'Ω).trans
    (connectedComponentIn_eq ha').symm.subset
  refine ⟨ball (π z) s,B,K,mem_ball_self hs,isOpen_ball,
    (Homeomorph.smul (γ : SL(2, ℝ))).isOpenMap _ isOpen_ball,
    image_mono ball_subset_closedBall,(isCompact_closedBall z r).image (continuous_const_smul γ),?_⟩
  intro w hw hwV
  have hwV' : π w ∈ V := hSV hwV
  obtain ⟨b,hb,hbProj⟩ := hLift (π w) hwV'
  have hwΩ : π w ∈ Ω := connectedComponentIn_subset (π ⁻¹' Ω) x hw
  have hbΩ : π b ∈ Ω := hbProj.symm ▸ hwΩ
  have hbE : b ∈ E := ⟨hb,hbΩ,hbProj.symm ▸ hwV'⟩
  have hγbC : γ • b ∈ C := hE'C ⟨b,hbE,rfl⟩
  have hEq : π (γ • b) = π w := (OrbitSurface.projection_smul Γ γ b).trans hbProj
  obtain ⟨g,hg⟩ := (OrbitSurface.projection_eq_iff H _ _).mp
    ((component_projection_eq_iff Γ Ω x (γ • b) w hγbC hw).mpr hEq)
  exact ⟨g,γ • b,⟨b,hb,rfl⟩,hg⟩

/-- The actual monodromy subgroup of a precompact connected original
domain is finitely generated from its one-sided boundary neighborhoods.
It applies to the literal transverse union in (X.6). -/
theorem actual_original_domain_stabilizer_top_fg
    (hΩ : IsOpen Ω) (hx : π x ∈ Ω) (hCompact : IsCompact (closure Ω))
    (hNear : ∀ p ∈ frontier Ω, ∀ V₀ ∈ 𝓝 p, ∃ V ∈ 𝓝 p, V ⊆ V₀ ∧ IsPreconnected (Ω ∩ V)) :
    (⊤ : Subgroup (componentGroup Γ Ω x)).FG := by
  classical
  choose V B K hVq hVOpen hB hBK hK hSheet using
    fun q : closure Ω => actual_original_domain_finite_sheet_neighborhoods Γ Ω x hΩ hx hNear q q.property
  obtain ⟨I,hCov⟩ := hCompact.elim_finite_subcover V hVOpen
    (fun q hq => mem_iUnion.mpr ⟨⟨q,hq⟩,hVq ⟨q,hq⟩⟩)
  let L := ⋃ i ∈ I, B i
  let M := ⋃ i ∈ I, K i
  have hL : IsOpen L := isOpen_iUnion fun i => isOpen_iUnion fun _ => hB i
  have hLM : L ⊆ M := iUnion_mono fun i => iUnion_mono fun _ => hBK i
  have hM : IsCompact M := I.finite_toSet.isCompact_biUnion fun i _ => hK i
  have hCL : C ⊆ ⋃ g : H, (fun z : ℍ => g • z) '' L := by
    intro w hw
    have hwΩ : π w ∈ Ω := connectedComponentIn_subset (π ⁻¹' Ω) x hw
    obtain ⟨i,hi⟩ := mem_iUnion.mp (hCov (subset_closure hwΩ))
    obtain ⟨hi',hwV⟩ := mem_iUnion.mp hi
    obtain ⟨g,z,hz,hz'⟩ := hSheet i w hw hwV
    exact mem_iUnion.mpr ⟨g,z,mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨hi',hz⟩⟩,hz'⟩
  let : DiscreteTopology H := SubgroupLoops.discrete_of_le H Γ (componentGroup_le Γ Ω x)
  have hCF : IsConnected C :=
    ⟨⟨x,mem_connectedComponentIn hx⟩,isPreconnected_connectedComponentIn⟩
  exact top_fg_of_connected_compact_translate_cover H C L M hCF
    (componentGroup_invariant Γ Ω x) hL hLM hM hCL

/-- The subgroup of the original matrix group has the same finite generators. -/
theorem actual_original_domain_stabilizer_fg
    (hΩ : IsOpen Ω) (hx : π x ∈ Ω) (hCompact : IsCompact (closure Ω))
    (hNear : ∀ p ∈ frontier Ω, ∀ V₀ ∈ 𝓝 p, ∃ V ∈ 𝓝 p, V ⊆ V₀ ∧ IsPreconnected (Ω ∩ V)) :
    (componentGroup Γ Ω x).FG := by
  have hTop := actual_original_domain_stabilizer_top_fg Γ Ω x hΩ hx hCompact hNear
  have hMap := subgroup_map_finite_generation (H).subtype ⊤ hTop
  rwa [Subgroup.map_top,Subgroup.range_subtype] at hMap


local instance : DiscreteTopology H := SubgroupLoops.discrete_of_le H Γ (componentGroup_le Γ Ω x)
local instance : IsCancelSMul H ℍ := SubgroupLoops.free_of_le H Γ (componentGroup_le Γ Ω x)

local notation "πH" => OrbitSurface.projection H
local notation "U" => πH '' C
local notation "ι" => SubgroupLoops.inclusion H Γ (componentGroup_le Γ Ω x)

/-- The original lift in its actual monodromy cover has compact closure.
The same finite collection of sheet charts used to obtain generators captures
all points of the original lift up to its own deck transformations. -/
theorem actual_original_domain_lift_closure_compact
    (hΩ : IsOpen Ω) (hx : π x ∈ Ω) (hCompact : IsCompact (closure Ω))
    (hNear : ∀ p ∈ frontier Ω, ∀ V₀ ∈ 𝓝 p, ∃ V ∈ 𝓝 p, V ⊆ V₀ ∧ IsPreconnected (Ω ∩ V)) :
    IsCompact (closure U) := by
  classical
  choose V B K hVq hVOpen hB hBK hK hSheet using
    fun q : closure Ω => actual_original_domain_finite_sheet_neighborhoods Γ Ω x hΩ hx hNear q q.property
  obtain ⟨I,hCov⟩ := hCompact.elim_finite_subcover V hVOpen
    (fun q hq => mem_iUnion.mpr ⟨⟨q,hq⟩,hVq ⟨q,hq⟩⟩)
  let M := ⋃ i ∈ I, K i
  have hM : IsCompact M := I.finite_toSet.isCompact_biUnion fun i _ => hK i
  have hπM : IsCompact (πH '' M) := hM.image (OrbitSurface.continuous_projection H)
  apply hπM.of_isClosed_subset isClosed_closure
  apply closure_minimal _ hπM.isClosed
  rintro _ ⟨w, hw, rfl⟩
  have hwΩ : π w ∈ Ω := connectedComponentIn_subset (π ⁻¹' Ω) x hw
  obtain ⟨i,hi⟩ := mem_iUnion.mp (hCov (subset_closure hwΩ))
  obtain ⟨hiI,hwV⟩ := mem_iUnion.mp hi
  obtain ⟨g,v,hv,hgv⟩ := hSheet i w hw hwV
  refine ⟨v,mem_iUnion₂.mpr ⟨i,hiI,hBK i hv⟩,?_⟩
  rw [← hgv, OrbitSurface.projection_smul]

omit [PathConnectedSpace Ω] in
/-- Both the interior and the physical original frontier lift injectively
to the same compact piece in the monodromy cover. The fibre claim concerns
the original unstraightened domain, with its actual deck group. -/
theorem actual_original_domain_closure_injOn
    (hΩ : IsOpen Ω)
    (hNear : ∀ p ∈ frontier Ω, ∀ V₀ ∈ 𝓝 p, ∃ V ∈ 𝓝 p, V ⊆ V₀ ∧ IsPreconnected (Ω ∩ V)) :
    InjOn ι (closure U) := by
  let : LocallyPathConnectedSpace ℍ := planeCoordinates.symm.locallyPathConnectedSpace
  have hOpen : IsOpen C := (hΩ.preimage (OrbitSurface.continuous_projection Γ)).connectedComponentIn
  have hPre :
      πH ⁻¹' closure U = closure C := by
    rw [(OrbitSurface.isOpenQuotientMap_projection H).isOpenMap.preimage_closure_eq_closure_preimage
      (OrbitSurface.continuous_projection H)]
    exact congrArg closure (ConvexDomain.preimage_imageDomain H C
      (componentGroup_invariant Γ Ω x))
  intro p hp q hq he
  obtain ⟨y,rfl⟩ := OrbitSurface.projection_surjective H p
  obtain ⟨z,rfl⟩ := OrbitSurface.projection_surjective H q
  change π y = π z at he
  change y ∈ πH ⁻¹' closure U at hp
  change z ∈ πH ⁻¹' closure U at hq
  rw [hPre] at hp hq
  by_cases hy : π y ∈ Ω
  · have hz : π z ∈ Ω := he ▸ hy
    exact (component_projection_eq_iff Γ Ω x y z
      (WP.V5.Stage1.CylinderArea.closure_connectedComponentIn_inter_subset _ _ ⟨hp,hy⟩)
      (WP.V5.Stage1.CylinderArea.closure_connectedComponentIn_inter_subset _ _ ⟨hq,hz⟩)).mpr he
  · have hz : π z ∉ Ω := he ▸ hy
    apply original_domain_upstairs_frontier_fibres Γ Ω hΩ hNear x y _ z _ he
    · rw [hOpen.frontier_eq]
      exact ⟨hp,fun hy' => hy (connectedComponentIn_subset (π ⁻¹' Ω) x hy')⟩
    · rw [hOpen.frontier_eq]
      exact ⟨hq,fun hz' => hz (connectedComponentIn_subset (π ⁻¹' Ω) x hz')⟩

/-- The original compact domain in its monodromy cover maps onto the exact
original closed domain, and its open part maps onto the original open domain. -/
theorem actual_original_domain_closure_image
    (hΩ : IsOpen Ω) (hx : π x ∈ Ω) (hCompact : IsCompact (closure Ω))
    (hNear : ∀ p ∈ frontier Ω, ∀ V₀ ∈ 𝓝 p, ∃ V ∈ 𝓝 p, V ⊆ V₀ ∧ IsPreconnected (Ω ∩ V)) :
    ι '' closure U = closure Ω := by
  have hImage : ι '' U = Ω := by
    rw [image_image]
    exact component_image_eq_region Γ Ω x hx
  have hCont : Continuous ι := (SubgroupLoops.inclusion H Γ (componentGroup_le Γ Ω x)).continuous
  refine Subset.antisymm ((image_closure_subset_closure_image hCont).trans_eq (congrArg closure hImage)) ?_
  calc
    closure Ω = closure (ι '' U) := congrArg closure hImage.symm
    _ ⊆ ι '' closure U := closure_minimal (image_mono subset_closure)
      ((actual_original_domain_lift_closure_compact Γ Ω x hΩ hx hCompact hNear).image
        hCont).isClosed

/-- The subset of the true cover above the given compact domain's closure
is the same compact domain, under the original point map. -/
def actual_original_domain_closure_homeomorph
    (hΩ : IsOpen Ω) (hx : π x ∈ Ω) (hCompact : IsCompact (closure Ω))
    (hNear : ∀ p ∈ frontier Ω, ∀ V₀ ∈ 𝓝 p, ∃ V ∈ 𝓝 p, V ⊆ V₀ ∧ IsPreconnected (Ω ∩ V)) :
    ↥(closure U) ≃ₜ ↥(closure Ω) := by
  letI : CompactSpace ↥(closure U) :=
    isCompact_iff_compactSpace.mp (actual_original_domain_lift_closure_compact Γ Ω x hΩ hx hCompact hNear)
  have hImg := actual_original_domain_closure_image Γ Ω x hΩ hx hCompact hNear
  let f (z : closure U) : closure Ω := ⟨ι z, hImg ▸ mem_image_of_mem ι z.property⟩
  have hI : Function.Injective f := by
    intro y z h
    apply Subtype.ext
    exact actual_original_domain_closure_injOn Γ Ω x hΩ hNear
      y.property z.property (congrArg Subtype.val h)
  have hS : Function.Surjective f := by
    intro z
    obtain ⟨y,hy,he⟩ := (hImg.symm ▸ z.property : z.val ∈ ι '' closure U)
    exact ⟨⟨y,hy⟩,Subtype.ext he⟩
  have hCont : Continuous ι := (SubgroupLoops.inclusion H Γ (componentGroup_le Γ Ω x)).continuous
  exact Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f ⟨hI,hS⟩)
    ((hCont.comp continuous_subtype_val).subtype_mk _)

/-- Lifting to the monodromy cover preserves the whole physical frontier,
including each boundary component before geodesic tightening. -/
theorem actual_original_domain_frontier_image
    (hΩ : IsOpen Ω) (hx : π x ∈ Ω) (hCompact : IsCompact (closure Ω))
    (hNear : ∀ p ∈ frontier Ω, ∀ V₀ ∈ 𝓝 p, ∃ V ∈ 𝓝 p, V ⊆ V₀ ∧ IsPreconnected (Ω ∩ V)) :
    ι '' frontier U = frontier Ω := by
  let : LocallyPathConnectedSpace ℍ := planeCoordinates.symm.locallyPathConnectedSpace
  have hU : IsOpen U := (OrbitSurface.isOpenQuotientMap_projection H).isOpenMap _
    (hΩ.preimage (OrbitSurface.continuous_projection Γ)).connectedComponentIn
  have hOpenImage : ι '' U = Ω := by
    rw [image_image]
    exact component_image_eq_region Γ Ω x hx
  have hClosedImage := actual_original_domain_closure_image Γ Ω x hΩ hx hCompact hNear
  rw [hU.frontier_eq, hΩ.frontier_eq]
  ext z
  constructor
  · rintro ⟨y,⟨hy,hyn⟩,rfl⟩
    refine ⟨hClosedImage ▸ mem_image_of_mem ι hy,?_⟩
    intro hz
    obtain ⟨w,hw,he⟩ := (hOpenImage.symm ▸ hz : ι y ∈ ι '' U)
    exact hyn ((actual_original_domain_closure_injOn Γ Ω x hΩ hNear
      (subset_closure hw) hy he) ▸ hw)
  · rintro ⟨hz,hzn⟩
    obtain ⟨y,hy,he⟩ := (hClosedImage.symm ▸ hz : z ∈ ι '' closure U)
    exact ⟨y,⟨hy,fun hy' => hzn (hOpenImage ▸ he ▸ mem_image_of_mem ι hy')⟩,he⟩

end WP.V5.Local.ConformalWitness.AnchoredHull
