import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicRegularLeafComponentFamily
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicRegularLeafFlowBranch

/-! Original component carriers as compact relative flow leaves. -/

noncomputable section
set_option autoImplicit false
open Set Function Filter Metric Topology
open scoped UpperHalfPlane MatrixGroups Interval
open WP.Geometry.HyperbolicModel ConvexDomain

namespace WP.Spectral.RelativeGeodesic

variable {Γ : Subgroup SL(2, ℝ)} [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] {C : Set ℍ}
local notation "X" => Space Γ C
local notation "Y" => OrbitSurface Γ

/-- The same original relative component in the ambient orbit surface. -/
def ambientRelativeLevelComponentCarrier (L : Set X) (k : ConnectedComponents L) : Set Y :=
  (Subtype.val : X → Y) '' relativeLevelComponentCarrier L k

private theorem image_connectedComponent_homeomorph {A B : Type*}
    [TopologicalSpace A] [TopologicalSpace B] (e : A ≃ₜ B) (x : A) :
    e '' connectedComponent x = connectedComponent (e x) := by
  refine (e.continuous.image_connectedComponent_subset x).antisymm ?_
  intro y hy
  refine ⟨e.symm y,?_,e.apply_symm_apply y⟩
  have h := e.symm.continuous.mapsTo_connectedComponent (e x) hy
  simpa only [e.symm_apply_apply] using h

omit [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] in
/-- Mapping the original relative component into the ambient surface
gives exactly the connected component in the image of the whole level. -/
theorem ambientRelativeLevelComponentCarrier_eq_connectedComponentIn
    (L : Set X) (x : L) :
    ambientRelativeLevelComponentCarrier L (ConnectedComponents.mk x) =
      connectedComponentIn ((Subtype.val : X → Y) '' L) x.val.val := by
  let B : Set Y := (Subtype.val : X → Y) '' L
  let E : L ≃ₜ B := Topology.IsEmbedding.subtypeVal.homeomorphImage L
  have hxB : x.val.val ∈ B := mem_image_of_mem _ x.property
  have hE := image_connectedComponent_homeomorph E x
  rw [ambientRelativeLevelComponentCarrier,relativeLevelComponentCarrier,
    connectedComponents_preimage_singleton,connectedComponentIn_eq_image hxB]
  calc
    Subtype.val '' ((Subtype.val : L → X) '' connectedComponent x) =
        Subtype.val '' (E '' connectedComponent x) := by
      rw [image_image,image_image]
      rfl
    _ = (Subtype.val : B → Y) '' connectedComponent ⟨x.val.val,hxB⟩ := by
      rw [hE]
      rfl

omit [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] in
/-- The ambient component carrier is compact, connected, and clopen
inside the image of the original compact locally connected level. -/
theorem ambientRelativeLevelComponentCarrier_properties
    (L : Set X) (hL : IsCompact L) [LocallyConnectedSpace L] (k : ConnectedComponents L) :
    let K := ambientRelativeLevelComponentCarrier L k
    let B : Set Y := (Subtype.val : X → Y) '' L
    K ⊆ B ∧ IsCompact K ∧ IsConnected K ∧ IsClopen ((Subtype.val : B → Y) ⁻¹' K) := by
  obtain ⟨x,rfl⟩ := ConnectedComponents.surjective_coe k
  let B : Set Y := (Subtype.val : X → Y) '' L
  let E : L ≃ₜ B := Topology.IsEmbedding.subtypeVal.homeomorphImage L
  have hxB : x.val.val ∈ B := mem_image_of_mem _ x.property
  let : LocallyConnectedSpace B := E.isQuotientMap.isCoinducing.locallyConnectedSpace
  let : CompactSpace B := isCompact_iff_compactSpace.mp (hL.image continuous_subtype_val)
  dsimp only
  rw [ambientRelativeLevelComponentCarrier_eq_connectedComponentIn L x]
  refine ⟨connectedComponentIn_subset B _,?_,isConnected_connectedComponentIn_iff.mpr hxB,?_⟩
  · rw [connectedComponentIn_eq_image hxB]
    exact isClosed_connectedComponent.isCompact.image continuous_subtype_val
  · rw [connectedComponentIn_eq_image hxB,Set.preimage_image_eq _ Subtype.val_injective]
    exact isClopen_connectedComponent

/-- A relatively open component of a regular level contains another
point in every whole or one-sided level chart. -/
theorem exists_ne_of_relatively_open_level_slice {Z : Type*} [TopologicalSpace Z]
    (L D : Set Z) (hDL : D ⊆ L) (hD : IsOpen ((Subtype.val : L → Z) ⁻¹' D))
    (x : Z) (hx : x ∈ D) (e : OpenPartialHomeomorph Z (ℝ × ℝ)) (he : x ∈ e.source)
    (c : ℝ) (J : Set ℝ) (hJ : J = univ ∨ J = Iic 0)
    (hChart : ∀ z ∈ e.source, z ∈ L ↔ (e z).1 = c ∧ (e z).2 ∈ J) :
    ∃ y ∈ D, y ≠ x := by
  obtain ⟨O,hO,hOD⟩ := isOpen_induced_iff.mp hD
  have hxO : x ∈ O := by
    have hm : (⟨x,hDL hx⟩ : L) ∈ (Subtype.val : L → Z) ⁻¹' D := hx
    rw [← hOD] at hm
    exact hm
  let A := e.source ∩ O
  have hA : IsOpen A := e.open_source.inter hO
  have hxA : x ∈ A := ⟨he,hxO⟩
  have hImg := e.isOpen_image_of_subset_source hA inter_subset_left
  obtain ⟨ε,hε,hB⟩ := Metric.mem_nhds_iff.mp (hImg.mem_nhds (mem_image_of_mem _ hxA))
  let w : ℝ × ℝ := ((e x).1, (e x).2 - ε / 2)
  have hw : w ∈ ball (e x) ε := by
    rw [mem_ball,Prod.dist_eq,max_lt_iff]
    change dist (e x).1 (e x).1 < ε ∧ dist ((e x).2 - ε / 2) (e x).2 < ε
    rw [dist_self,Real.dist_eq,show (e x).2 - ε / 2 - (e x).2 = -(ε / 2) by ring,
      abs_neg,abs_of_pos (half_pos hε)]
    exact ⟨hε,half_lt_self hε⟩
  obtain ⟨y,hy,hY⟩ := hB hw
  have hxChart := (hChart x he).mp (hDL hx)
  have hwJ : w.2 ∈ J := by
    rcases hJ with h | h
    · rw [h]; trivial
    · have hcut : (e x).2 ≤ 0 := by simpa only [h,mem_Iic] using hxChart.2
      rw [h]
      change (e x).2 - ε / 2 ≤ 0
      linarith
  have hyL : y ∈ L := (hChart y hy.1).mpr (by rw [hY]; exact ⟨hxChart.1,hwJ⟩)
  have hyD : y ∈ D := by
    have hm : (⟨y,hyL⟩ : L) ∈ (Subtype.val : L → Z) ⁻¹' O := hy.2
    rw [hOD] at hm
    exact hm
  refine ⟨y,hyD,?_⟩
  intro hEq
  have h := congrArg Prod.snd (hEq ▸ hY : e x = w)
  change (e x).2 = (e x).2 - ε / 2 at h
  linarith

section Flow

variable {Z : Type*} [TopologicalSpace Z] [AddAction ℝ Z]

/-- A continuous orbit segment staying in the whole level cannot leave
the connected component of its starting point within that level. -/
theorem flowTimeComponent_connectedComponentIn_eq
    (L : Set Z) (x : Z) (_hx : x ∈ L) (hF : Continuous (fun t : ℝ => t +ᵥ x)) :
    flowTimeComponent (connectedComponentIn L x) x = flowTimeComponent L x := by
  ext t
  constructor
  · intro ht s hs
    exact connectedComponentIn_subset L x (ht hs)
  · intro ht s hs
    let V := (fun t : ℝ => t +ᵥ x) '' [[(0 : ℝ),t]]
    have hV : IsPreconnected V := by
      exact (show IsPreconnected ([[0,t]] : Set ℝ) from isPreconnected_Icc).image
        (fun t : ℝ => t +ᵥ x) hF.continuousOn
    have hxV : x ∈ V := ⟨0,left_mem_uIcc,zero_vadd _ _⟩
    have hVL : V ⊆ L := by
      rintro _ ⟨u,hu,rfl⟩
      exact ht hu
    exact hV.subset_connectedComponentIn hxV hVL (mem_image_of_mem _ hs)

/-- The zero-time open bands for the whole original level restrict to
zero-time open bands of each particular ambient connected component. -/
theorem component_flowTimeComponentMap_near_zero
    (L : Set Z) (x : Z) (hx : x ∈ L) (y : connectedComponentIn L x)
    (hF : Continuous (fun t : ℝ => t +ᵥ y.val))
    (hNear : ∀ z : L, ∀ B : Set ℝ, IsOpen B → (0 : ℝ) ∈ B →
      flowTimeComponentMap L z.val '' ((Subtype.val : flowTimeComponent L z.val → ℝ) ⁻¹' B) ∈ 𝓝 z)
    (B : Set ℝ) (hB : IsOpen B) (h0B : (0 : ℝ) ∈ B) :
    flowTimeComponentMap (connectedComponentIn L x) y.val ''
      ((Subtype.val : flowTimeComponent (connectedComponentIn L x) y.val → ℝ) ⁻¹' B) ∈ 𝓝 y := by
  let K := connectedComponentIn L x
  have hKL : K ⊆ L := connectedComponentIn_subset L x
  let j : K → L := inclusion hKL
  have hJ : Continuous j := continuous_inclusion hKL
  have hKY : connectedComponentIn L y.val = K := (connectedComponentIn_eq y.property).symm
  have hT : flowTimeComponent K y.val = flowTimeComponent L y.val := by
    rw [← hKY]
    exact flowTimeComponent_connectedComponentIn_eq L y.val (hKL y.property) hF
  have hN : j ⁻¹' (flowTimeComponentMap L (j y).val ''
      ((Subtype.val : flowTimeComponent L (j y).val → ℝ) ⁻¹' B)) ∈ 𝓝 y :=
    hJ.continuousAt (hNear (j y) B hB h0B)
  apply mem_of_superset hN
  intro z hz
  obtain ⟨t,ht,he⟩ := hz
  let s : flowTimeComponent K y.val := ⟨t.val,by rw [hT]; exact t.property⟩
  have he' : t.val +ᵥ y.val = z.val := congrArg (fun q : L => q.val) he
  exact ⟨s,ht,Subtype.ext he'⟩

/-- Local openness for the whole relative level yields the required
open-map restricted trajectories on each ambient component. -/
theorem isOpenMap_flowTimeComponentMap_on_connectedComponentIn
    (L : Set Z) (x : Z) (hx : x ∈ L)
    (hF : ∀ y ∈ L, Continuous (fun t : ℝ => t +ᵥ y))
    (hNear : ∀ z : L, ∀ B : Set ℝ, IsOpen B → (0 : ℝ) ∈ B →
      flowTimeComponentMap L z.val '' ((Subtype.val : flowTimeComponent L z.val → ℝ) ⁻¹' B) ∈ 𝓝 z)
    (y : Z) : IsOpenMap (flowTimeComponentMap (connectedComponentIn L x) y) :=
  isOpenMap_flowTimeComponentMap_of_near_zero _
    (fun z => component_flowTimeComponentMap_near_zero L x hx z
      (hF z.val (connectedComponentIn_subset L x z.property)) hNear) y

end Flow

end WP.Spectral.RelativeGeodesic
