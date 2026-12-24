import Papers.WP.Proof.Topology.ActualFiniteCutGlobalComponentFactory

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped UpperHalfPlane MatrixGroups Topology
open Set Metric _root_.Topology

namespace WP.Geometry.HyperbolicModel.FiniteCut.GlobalFactory

open PrimitiveAxisBridge ConvexDomain IntrinsicBoundary RegionCompletion Axial
open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicMargulis

variable (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
variable (F : Finset (Classes.Primitive Δ))

abbrev groupAt (v : Components Δ F) : Subgroup SL(2, ℝ) := pieceGroup Δ F (lift Δ F v)

/-- One actual depth avoids every lifted cut, uniformly over all ambient parabolics. -/
def ambientCuspDepth : ℝ := (exists_uniform_cut_cusp_depth Δ F).choose

theorem ambientCuspDepth_pos : 0 < ambientCuspDepth Δ F :=
  (exists_uniform_cut_cusp_depth Δ F).choose_spec.1

theorem ambientCuspDepth_lt_quarter : ambientCuspDepth Δ F < 1 / 4 :=
  (exists_uniform_cut_cusp_depth Δ F).choose_spec.2.1

theorem ambientCuspDepth_avoid (γ : Δ) (hne : γ ≠ 1) :
    displacementRegion γ (ambientCuspDepth Δ F) ⊆ cutOpen Δ F :=
  (exists_uniform_cut_cusp_depth Δ F).choose_spec.2.2 γ hne

theorem ambient_cusp_nonempty (c : ParabolicCuspClass Δ) :
    (cuspClassRegionAt Δ (ambientCuspDepth Δ F) c).Nonempty := by
  rw [cuspClassRegionAt_representative]
  exact cuspRegion_nonempty Δ _ (ambientCuspDepth_pos Δ F)
    (ambientCuspDepth_lt_quarter Δ F).le _ (cuspClassPrimitive Δ c).property

theorem ambient_cusp_avoids_cut (c : ParabolicCuspClass Δ) :
    cuspClassRegionAt Δ (ambientCuspDepth Δ F) c ⊆ complement Δ F := by
  rw [cuspClassRegionAt_representative]
  rintro _ ⟨x, hx, rfl⟩
  exact ambientCuspDepth_avoid Δ F _ (cuspClassPrimitive Δ c).property.1 hx

theorem ambient_cusp_preconnected (c : ParabolicCuspClass Δ) :
    IsPreconnected (cuspClassRegionAt Δ (ambientCuspDepth Δ F) c) := by
  rw [cuspClassRegionAt_representative]
  exact (parabolic_displacement_preconnected (cuspClassFrame Δ c)
    (cuspClassPrimitive Δ c).val (cuspClassShift Δ c) (ambientCuspDepth Δ F)
    (cuspClassShift_ne_zero Δ c) (ambientCuspDepth_pos Δ F) (cuspClassFrame_form Δ c)).image _
      (OrbitSurface.continuous_projection Δ).continuousOn

def cuspPoint (c : ParabolicCuspClass Δ) : complement Δ F :=
  ⟨(ambient_cusp_nonempty Δ F c).choose,
    ambient_cusp_avoids_cut Δ F c (ambient_cusp_nonempty Δ F c).choose_spec⟩

theorem cuspPoint_mem (c : ParabolicCuspClass Δ) :
    (cuspPoint Δ F c).val ∈ cuspClassRegionAt Δ (ambientCuspDepth Δ F) c :=
  (ambient_cusp_nonempty Δ F c).choose_spec

/-- A cusp is assigned by its entire genuine deep region, not by its numerical label. -/
def cuspVertex (c : ParabolicCuspClass Δ) : Components Δ F :=
  ConnectedComponents.mk (cuspPoint Δ F c)

theorem ambient_cusp_in_vertex (c : ParabolicCuspClass Δ) :
    cuspClassRegionAt Δ (ambientCuspDepth Δ F) c ⊆ componentImage Δ F (cuspVertex Δ F c) := by
  have hp : IsPreconnected ((Subtype.val : complement Δ F → OrbitSurface Δ) ⁻¹'
      cuspClassRegionAt Δ (ambientCuspDepth Δ F) c) := by
    apply IsInducing.subtypeVal.isPreconnected_image.mp
    rw [Subtype.image_preimage_coe, inter_eq_right.mpr (ambient_cusp_avoids_cut Δ F c)]
    exact ambient_cusp_preconnected Δ F c
  intro p hpc
  have hp' : (⟨p, ambient_cusp_avoids_cut Δ F c hpc⟩ : complement Δ F) ∈
      connectedComponent (cuspPoint Δ F c) :=
    hp.subset_connectedComponent (cuspPoint_mem Δ F c) hpc
  exact (componentImage_iff Δ F _ _).mpr (ConnectedComponents.coe_eq_coe'.mpr hp')

/-- The original matrix-induced maps are the literal forward function. -/
def globalCuspMap (p : Σ v : Components Δ F, ParabolicCuspClass (groupAt Δ F v)) :
    ParabolicCuspClass Δ :=
  finiteCutCuspClassMap Δ F (lift Δ F p.1) (lift_mem Δ F p.1) p.2

theorem globalCuspMap_forward (v : Components Δ F) (c : ParabolicCuspClass (groupAt Δ F v)) :
    globalCuspMap Δ F ⟨v, c⟩ =
      finiteCutCuspClassMap Δ F (lift Δ F v) (lift_mem Δ F v) c := rfl

theorem piece_cusp_region_subset (v : Components Δ F) (c : ParabolicCuspClass (groupAt Δ F v))
    (e : ℝ) (he : e ≤ finiteCutCuspDepth Δ F (lift Δ F v) (lift_mem Δ F v)) :
    cuspClassRegionAt Δ e (globalCuspMap Δ F ⟨v, c⟩) ⊆ componentImage Δ F v := by
  have hs : cuspClassRegionAt (groupAt Δ F v) e c ⊆
      componentOrbitImage Δ F (lift Δ F v) := by
    rw [cuspClassRegionAt_representative]
    rintro _ ⟨x, hx, rfl⟩
    refine ⟨x, (finiteCutCuspRegion_inside Δ F (lift Δ F v) (lift_mem Δ F v)
      (cuspClassPrimitive (groupAt Δ F v) c).val
      (cuspClassPrimitive (groupAt Δ F v) c).property.1
      (cuspClassPrimitive (groupAt Δ F v) c).property.2.1).2 ?_, rfl⟩
    change dist x ((cuspClassPrimitive (groupAt Δ F v) c).val • x) <
      2 * finiteCutCuspDepth Δ F (lift Δ F v) (lift_mem Δ F v)
    change dist x ((cuspClassPrimitive (groupAt Δ F v) c).val • x) < 2 * e at hx
    linarith
  rw [globalCuspMap_forward, ← finiteCutCuspRegion_ambient Δ F (lift Δ F v) (lift_mem Δ F v) e c]
  rintro _ ⟨p, hp, rfl⟩
  exact (ambientMap_image_component Δ F (lift Δ F v)).subset ⟨p, hs hp, rfl⟩

/-- Intrinsic cusps belonging to different real components cannot merge in Δ. -/
theorem globalCuspMap_injective : Function.Injective (globalCuspMap Δ F) := by
  rintro ⟨v, c⟩ ⟨w, d⟩ heq
  let e := min (finiteCutCuspDepth Δ F (lift Δ F v) (lift_mem Δ F v))
    (finiteCutCuspDepth Δ F (lift Δ F w) (lift_mem Δ F w))
  have hepos : 0 < e := lt_min (finiteCutCuspDepth_pos Δ F _ _) (finiteCutCuspDepth_pos Δ F _ _)
  have heqtr : e ≤ 1 / 4 := (min_le_left _ _).trans
    (finiteCutCuspDepth_lt_quarter Δ F _ _).le
  let a := globalCuspMap Δ F ⟨v, c⟩
  have hn : (cuspClassRegionAt Δ e a).Nonempty := by
    rw [cuspClassRegionAt_representative]
    exact cuspRegion_nonempty Δ e hepos heqtr _ (cuspClassPrimitive Δ a).property
  obtain ⟨p, hp⟩ := hn
  change p ∈ cuspClassRegionAt Δ e (globalCuspMap Δ F ⟨v, c⟩) at hp
  have hpv := piece_cusp_region_subset Δ F v c e (min_le_left _ _) hp
  have hpw := piece_cusp_region_subset Δ F w d e (min_le_right _ _) (heq ▸ hp)
  have hpc : p ∈ complement Δ F := ambient_image_subset Δ F _ hpv
  have hvw : v = w := ((componentImage_iff Δ F v ⟨p, hpc⟩).mp hpv).symm.trans
    ((componentImage_iff Δ F w ⟨p, hpc⟩).mp hpw)
  subst w
  have hcd := finiteCutCuspClassMap_injective Δ F (lift Δ F v) (lift_mem Δ F v) heq
  change c = d at hcd
  subst d
  rfl

/-- Actual parabolic conjugation preserves the original primitive matrix property. -/
def conjugateParabolic (γ : primitiveParabolics Δ) (δ : Δ) : primitiveParabolics Δ := by
  refine ⟨δ * γ.val * δ⁻¹, ?_, ?_, FreeLoops.primitive_of_conjugate δ γ.val γ.property.2.2⟩
  · intro h
    apply γ.property.1
    calc
      γ.val = δ⁻¹ * (δ * γ.val * δ⁻¹) * δ := by group
      _ = 1 := by rw [h]; group
  · change |Matrix.trace ((δ : SL(2, ℝ)) * γ.val * (δ : SL(2, ℝ))⁻¹).val| = 2
    rw [trace_conjugate]
    exact γ.property.2.1

theorem conjugateParabolic_class (γ : primitiveParabolics Δ) (δ : Δ) :
    (Quotient.mk (parabolicCuspSetoid Δ) (conjugateParabolic Δ γ δ) : ParabolicCuspClass Δ) =
      Quotient.mk (parabolicCuspSetoid Δ) γ :=
  ((parabolicCuspClass_eq_iff Δ γ (conjugateParabolic Δ γ δ)).mpr ⟨δ, Or.inl rfl⟩).symm

def restrictParabolic (v : Components Δ F) (γ : primitiveParabolics Δ)
    (hγ : (γ.val : SL(2, ℝ)) ∈ groupAt Δ F v) : primitiveParabolics (groupAt Δ F v) := by
  refine ⟨⟨γ.val, hγ⟩, ?_, γ.property.2.1, ?_⟩
  · intro h
    exact γ.property.1 (Subtype.ext (congrArg (fun g : groupAt Δ F v => g.val) h))
  · intro η m hm he
    let ηΔ : Δ := ⟨η.val, pieceGroup_le Δ F (lift Δ F v) η.property⟩
    exact γ.property.2.2 ηΔ m hm (Subtype.ext
      (congrArg (fun g : groupAt Δ F v => g.val) he))

theorem promote_restrictParabolic (v : Components Δ F) (γ : primitiveParabolics Δ)
    (hγ : (γ.val : SL(2, ℝ)) ∈ groupAt Δ F v) :
    promotePieceParabolic Δ F (lift Δ F v) (lift_mem Δ F v)
      (restrictParabolic Δ F v γ hγ) = γ := by
  exact Subtype.ext (Subtype.ext rfl)

/-- Every ambient cusp is realized by a true primitive parabolic of its actual component. -/
theorem exists_cusp_at_vertex (c : ParabolicCuspClass Δ) :
    ∃ d : ParabolicCuspClass (groupAt Δ F (cuspVertex Δ F c)),
      globalCuspMap Δ F ⟨cuspVertex Δ F c, d⟩ = c := by
  let γ := cuspClassPrimitive Δ c
  let e := ambientCuspDepth Δ F
  obtain ⟨_, x, hx, _⟩ := cuspRegion_nonempty Δ e (ambientCuspDepth_pos Δ F)
    (ambientCuspDepth_lt_quarter Δ F).le γ.val γ.property
  have hpc : OrbitSurface.projection Δ x ∈ cuspClassRegionAt Δ e c := by
    rw [cuspClassRegionAt_representative]
    exact ⟨x, hx, rfl⟩
  let v := cuspVertex Δ F c
  obtain ⟨y, hy, hπ⟩ := ambient_cusp_in_vertex Δ F c hpc
  obtain ⟨δ, hδ⟩ := (OrbitSurface.projection_eq_iff Δ x y).mp hπ.symm
  have hxcut := ambientCuspDepth_avoid Δ F γ.val γ.property.1 hx
  have hD : displacementRegion γ.val e ⊆ cutComponent Δ F x := by
    have hp := parabolic_displacement_preconnected (cuspClassFrame Δ c) γ.val
      (cuspClassShift Δ c) e (cuspClassShift_ne_zero Δ c)
      (ambientCuspDepth_pos Δ F) (cuspClassFrame_form Δ c)
    exact hp.subset_connectedComponentIn hx (ambientCuspDepth_avoid Δ F γ.val γ.property.1)
  have hγx : (γ.val : SL(2, ℝ)) • x ∈ displacementRegion γ.val e := by
    change dist (γ.val • x) (γ.val • (γ.val • x)) < 2 * e
    rw [(OrbitSurface.isometry_action Δ γ.val).dist_eq]
    exact hx
  have hU : (fun p : ℍ => δ • p) '' cutComponent Δ F x =
      cutComponent Δ F (lift Δ F v) := by
    rw [image_cutComponent Δ F δ x hxcut, hδ,
      ← cutComponent_eq_of_mem Δ F (lift Δ F v) y hy]
  let η := conjugateParabolic Δ γ δ
  have hηy : η.val • y ∈ cutComponent Δ F (lift Δ F v) := by
    rw [← hδ]
    change ((δ : SL(2, ℝ)) * γ.val * (δ : SL(2, ℝ))⁻¹) • ((δ : SL(2, ℝ)) • x) ∈ _
    rw [mul_smul, mul_smul, inv_smul_smul]
    exact hU.subset ⟨γ.val • x, hD hγx, rfl⟩
  have hη : (η.val : SL(2, ℝ)) ∈ groupAt Δ F v :=
    Subgroup.mem_map.mpr ⟨η.val,
      mem_pieceStabilizer_of_point Δ F (lift Δ F v) η.val y hy hηy, rfl⟩
  let d := restrictParabolic Δ F v η hη
  refine ⟨Quotient.mk (parabolicCuspSetoid (groupAt Δ F v)) d, ?_⟩
  change (Quotient.mk (parabolicCuspSetoid Δ)
    (promotePieceParabolic Δ F (lift Δ F v) (lift_mem Δ F v) d) : ParabolicCuspClass Δ) = c
  rw [show promotePieceParabolic Δ F (lift Δ F v) (lift_mem Δ F v) d = η from
    promote_restrictParabolic Δ F v η hη, conjugateParabolic_class]
  exact Quotient.out_eq c

theorem globalCuspMap_surjective : Function.Surjective (globalCuspMap Δ F) := by
  intro c
  obtain ⟨d, hd⟩ := exists_cusp_at_vertex Δ F c
  exact ⟨⟨cuspVertex Δ F c, d⟩, hd⟩

/-- All true piece cusp classes partition exactly the true ambient cusp classes. -/
def globalCuspEquiv :
    (Σ v : Components Δ F, ParabolicCuspClass (groupAt Δ F v)) ≃ ParabolicCuspClass Δ :=
  Equiv.ofBijective (globalCuspMap Δ F)
    ⟨globalCuspMap_injective Δ F, globalCuspMap_surjective Δ F⟩

theorem globalCuspEquiv_forward (p : Σ v : Components Δ F, ParabolicCuspClass (groupAt Δ F v)) :
    globalCuspEquiv Δ F p = finiteCutCuspClassMap Δ F (lift Δ F p.1) (lift_mem Δ F p.1) p.2 := rfl

theorem globalCuspMap_vertex (p : Σ v : Components Δ F, ParabolicCuspClass (groupAt Δ F v)) :
    cuspVertex Δ F (globalCuspMap Δ F p) = p.1 := by
  obtain ⟨d, hd⟩ := exists_cusp_at_vertex Δ F (globalCuspMap Δ F p)
  exact congrArg Sigma.fst (globalCuspMap_injective Δ F hd)

def cuspFiberEquiv (v : Components Δ F) :
    ParabolicCuspClass (groupAt Δ F v) ≃ {c : ParabolicCuspClass Δ // cuspVertex Δ F c = v} :=
  Equiv.ofBijective (fun d => ⟨globalCuspMap Δ F ⟨v, d⟩, globalCuspMap_vertex Δ F ⟨v, d⟩⟩) (by
    constructor
    · intro a b he
      exact finiteCutCuspClassMap_injective Δ F (lift Δ F v) (lift_mem Δ F v)
        (congrArg Subtype.val he)
    · rintro ⟨c, hc⟩
      subst v
      obtain ⟨d, hd⟩ := exists_cusp_at_vertex Δ F c
      exact ⟨d, Subtype.ext hd⟩)

theorem cuspFiberEquiv_forward (v : Components Δ F) (d : ParabolicCuspClass (groupAt Δ F v)) :
    (cuspFiberEquiv Δ F v d).val =
      finiteCutCuspClassMap Δ F (lift Δ F v) (lift_mem Δ F v) d := rfl

end WP.Geometry.HyperbolicModel.FiniteCut.GlobalFactory
