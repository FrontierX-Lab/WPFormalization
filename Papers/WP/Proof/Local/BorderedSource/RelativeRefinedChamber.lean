import Papers.WP.Proof.Geometry.ActualCoreDoubleSeam.Factories
import Papers.WP.Proof.Geometry.CoherentPrimitiveTransport.Periodic

/-! Cutting the actual convex core along an interior waist can be read by
inserting its promoted class into the true finite seam in the even double. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1700000
open Set
open scoped UpperHalfPlane MatrixGroups Topology Pointwise Classical

namespace WP.V5.Stage1.CoreDoubleSeam

open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.ConvexDomain
open PrimitiveAxisBridge WP.External.HyperbolicPacking WP.V5.Stage1.PrimitiveTransport

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
  (C : Set ℍ) (hi : Invariant Γ C) (hc : IsClosed C) (hconv : GeodesicallyConvex C)
  (hgeo : LocallyGeodesicBoundary C) (o : ℍ) (ho : o ∈ interior C)

local notation "E" => wallEvenSL Γ C o ho
local notation "PCL" => promotePrimitiveClass Γ C hi hc hconv hgeo o ho
local notation "p" => wallLeftMap Γ C o ho
include hi hc hconv hgeo

/-- Same physical point pairs in the original core and the actual
even-double image. This applies to interior points as well as seams. -/
theorem double_projection_eq_core (x y : C) :
    OrbitSurface.projection E x = OrbitSurface.projection E y ↔
      OrbitSurface.projection Γ x = OrbitSurface.projection Γ y := by
  let := wallEvenSL_discrete Γ C hi hc hconv hgeo o ho
  let := wallEvenSL_free Γ C hi hc hconv hgeo o ho
  have hI : Function.Injective p :=
    (wallOrbitMap_isometry Γ C o ho hi hc hconv hgeo 1 (wallGeneratedGroup Γ C o ho).one_mem).injective
  rw [← wallLeftMap_restricted Γ C o ho x, ← wallLeftMap_restricted Γ C o ho y,
    hI.eq_iff]
  change restrictedProjection Γ C x = restrictedProjection Γ C y ↔ _
  exact Subtype.val_injective.eq_iff.symm

/-- A simple native primitive retains its simplicity on the same whole
physical period after inclusion in the even double. -/
theorem promoted_simple_native_class (c : Classes.Primitive Γ)
    (hs : InjOn (OrbitSurface.projection Γ ∘ (Classes.representative Γ c).axis)
      (Ico 0 (Classes.length Γ c))) :
    InjOn (OrbitSurface.projection E ∘ (Classes.representative E (PCL c)).axis)
      (Ico 0 (Classes.length E (PCL c))) := by
  let := wallEvenSL_discrete Γ C hi hc hconv hgeo o ho
  let := wallEvenSL_free Γ C hi hc hconv hgeo o ho
  let u := Classes.representative Γ c
  let v := promoteClosedCutAxis Γ C hi hc hconv hgeo o ho u
  have hC := primitiveAxis_range_subset Γ C hi hc hconv ⟨o,interior_subset ho⟩ u
  have hv : Classes.classOf E v = PCL c := by
    rw [← promotePrimitiveClass_classOf,Classes.class_representative]
  have hrel := (Classes.class_eq_iff E v (Classes.representative E (PCL c))).mp
    (hv.trans (Classes.class_representative E _).symm)
  apply FreeLoops.injOn_Ico_of_period_congruence _ _ (Classes.length_pos E _)
  apply FreeLoops.primitiveAxis_congruence_of_relation E v _ hrel
  intro s t h
  have hProj := (double_projection_eq_core Γ C hi hc hconv hgeo o ho
    ⟨u.axis s,hC (mem_range_self s)⟩ ⟨u.axis t,hC (mem_range_self t)⟩).mp h
  exact period_congruence_of_injOn _ _ u.period_pos (rawAxis_projected_periodic Γ u) hs s t hProj

/-- A physical interior waist and the original boundary seams form the
same true disjoint simple family in the even double. -/
theorem refined_interior_cut_simple_disjoint
    (hB : IsCompact (boundary Γ C)) (c : Classes.Primitive Γ)
    (hs : InjOn (OrbitSurface.projection Γ ∘ (Classes.representative Γ c).axis)
      (Ico 0 (Classes.length Γ c)))
    (hInterior : Classes.trace Γ c ⊆ interior (imageDomain Γ C)) :
    let F := seamClasses Γ C hi hc hconv hgeo o ho hB
    let K := insert (PCL c) F
    PCL c ∉ F ∧
    (∀ a ∈ K, InjOn (OrbitSurface.projection E ∘ (Classes.representative E a).axis)
      (Ico 0 (Classes.length E a))) ∧
    (∀ a ∈ K, ∀ b ∈ K, a ≠ b → Disjoint (Classes.trace E a) (Classes.trace E b)) := by
  let := wallEvenSL_discrete Γ C hi hc hconv hgeo o ho
  let := wallEvenSL_free Γ C hi hc hconv hgeo o ho
  let F := seamClasses Γ C hi hc hconv hgeo o ho hB
  have hI : Function.Injective p :=
    (wallOrbitMap_isometry Γ C o ho hi hc hconv hgeo 1 (wallGeneratedGroup Γ C o ho).one_mem).injective
  have hSep (a : Classes.Primitive E) (ha : a ∈ F) :
      Disjoint (Classes.trace E (PCL c)) (Classes.trace E a) := by
    rw [promoted_trace_eq]
    apply Set.disjoint_left.mpr
    rintro q ⟨x,hx,rfl⟩ hq
    have hqF : p x ∈ FiniteCut.cutTrace E F := ⟨a,ha,hq⟩
    rw [seam_cutTrace_eq Γ C hi hc hconv hgeo o ho hB] at hqF
    obtain ⟨y,hy,he⟩ := hqF
    have hyX := hI he
    change y.val ∈ frontier (imageDomain Γ C) at hy
    rw [hyX] at hy
    exact disjoint_interior_frontier.le_bot ⟨hInterior hx,hy⟩
  refine ⟨?_,?_,?_⟩
  · intro hIn
    have hDis := hSep (PCL c) hIn
    exact Set.disjoint_left.mp hDis ⟨_,mem_range_self 0,rfl⟩ ⟨_,mem_range_self 0,rfl⟩
  · intro a ha
    rcases Finset.mem_insert.mp ha with rfl | ha
    · exact promoted_simple_native_class Γ C hi hc hconv hgeo o ho c hs
    · exact seamClasses_simple Γ C hi hc hconv hgeo o ho hB a ha
  · intro a ha b hb hne
    rcases Finset.mem_insert.mp ha with rfl | ha
    · rcases Finset.mem_insert.mp hb with rfl | hb
      · exact (hne rfl).elim
      · exact hSep b hb
    · rcases Finset.mem_insert.mp hb with rfl | hb
      · exact (hSep a ha).symm
      · exact seamClasses_disjoint Γ C hi hc hconv hgeo o ho hB a ha b hb hne

/-- On the actual closed core, the new cut removes exactly the lifts of
the same original physical class. -/
theorem promoted_trace_mem_iff_core (c : Classes.Primitive Γ) (x : C) :
    OrbitSurface.projection E x ∈ Classes.trace E (PCL c) ↔
      OrbitSurface.projection Γ x ∈ Classes.trace Γ c := by
  have hC := primitiveAxis_range_subset Γ C hi hc hconv ⟨o,interior_subset ho⟩
    (Classes.representative Γ c)
  rw [promotePrimitiveClass_whole_trace, Classes.trace]
  change OrbitSurface.projection E x ∈
    OrbitSurface.projection E '' range (Classes.representative Γ c).axis ↔
    OrbitSurface.projection Γ x ∈
      OrbitSurface.projection Γ '' range (Classes.representative Γ c).axis
  constructor
  · rintro ⟨y,hy,he⟩
    exact ⟨y,hy,(double_projection_eq_core Γ C hi hc hconv hgeo o ho ⟨y,hC hy⟩ x).mp he⟩
  · rintro ⟨y,hy,he⟩
    exact ⟨y,hy,(double_projection_eq_core Γ C hi hc hconv hgeo o ho ⟨y,hC hy⟩ x).mpr he⟩

/-- The refined lift is precisely the relative complement inside the
original core. The same frame and the same point remain fixed. -/
theorem refined_interior_cutComponent
    (hB : IsCompact (boundary Γ C)) (c : Classes.Primitive Γ)
    (z : ℍ) (hz : z ∈ interior C) (hZ : OrbitSurface.projection Γ z ∉ Classes.trace Γ c) :
    FiniteCut.cutComponent E (insert (PCL c) (seamClasses Γ C hi hc hconv hgeo o ho hB)) z =
      connectedComponentIn (interior C ∩ (OrbitSurface.projection Γ ⁻¹' Classes.trace Γ c)ᶜ) z := by
  let := wallEvenSL_discrete Γ C hi hc hconv hgeo o ho
  let := wallEvenSL_free Γ C hi hc hconv hgeo o ho
  let F := seamClasses Γ C hi hc hconv hgeo o ho hB
  let F' := insert (PCL c) F
  let U := interior C ∩ (OrbitSurface.projection Γ ⁻¹' Classes.trace Γ c)ᶜ
  have hSub : interior C ⊆ FiniteCut.cutOpen E F :=
    interior_subset_cutOpen Γ C hi hc hconv hgeo o ho hB
  have hCore : FiniteCut.cutComponent E F z = interior C := by
    have hO := cutComponent_eq_interior Γ C hi hc hconv hgeo o ho hB
    rw [← hO]
    exact (FiniteCut.cutComponent_eq_of_mem E F o z (hO.symm ▸ hz)).symm
  have hOpen (x : ℍ) :
      x ∈ FiniteCut.cutOpen E F' ↔ x ∈ FiniteCut.cutOpen E F ∧
        OrbitSurface.projection E x ∉ Classes.trace E (PCL c) := by
    change OrbitSurface.projection E x ∉ FiniteCut.cutTrace E F' ↔ _
    have hT : FiniteCut.cutTrace E F' = Classes.trace E (PCL c) ∪ FiniteCut.cutTrace E F := by
      ext r
      simp only [FiniteCut.cutTrace, F', mem_ofPred_eq, Finset.mem_insert, mem_union]
      aesop
    rw [hT,mem_union,not_or]
    exact and_comm
  have hU : U ⊆ FiniteCut.cutOpen E F' := by
    intro x hx
    exact (hOpen x).mpr ⟨hSub hx.1,fun h =>
      hx.2 ((promoted_trace_mem_iff_core Γ C hi hc hconv hgeo o ho c
        ⟨x,interior_subset hx.1⟩).mp h)⟩
  have hUF : FiniteCut.cutComponent E F' z ⊆ U := by
    intro x hx
    have hxC : x ∈ interior C := by
      rw [← hCore]
      exact connectedComponentIn_mono z (fun y hy => ((hOpen y).mp hy).1) hx
    exact ⟨hxC,fun h => ((hOpen x).mp (FiniteCut.cutComponent_subset E F' z hx)).2
      ((promoted_trace_mem_iff_core Γ C hi hc hconv hgeo o ho c
        ⟨x,interior_subset hxC⟩).mpr h)⟩
  change FiniteCut.cutComponent E F' z = connectedComponentIn U z
  exact Subset.antisymm
    (isPreconnected_connectedComponentIn.subset_connectedComponentIn
      (FiniteCut.mem_cutComponent E F' z (hU ⟨hz,hZ⟩)) hUF)
    (connectedComponentIn_mono z hU)

/-- In the double each refined component is precisely the intersection
of that actual marked complement component with the original interior. -/
theorem refined_cutComponent_eq_native_inter
    (hB : IsCompact (boundary Γ C)) (c : Classes.Primitive Γ)
    (z : ℍ) (hz : z ∈ interior C) (hZ : OrbitSurface.projection Γ z ∉ Classes.trace Γ c) :
    FiniteCut.cutComponent E (insert (PCL c) (seamClasses Γ C hi hc hconv hgeo o ho hB)) z =
      interior C ∩ FiniteCut.cutComponent Γ {c} z := by
  have hT : FiniteCut.cutTrace Γ {c} = Classes.trace Γ c := by
    ext q
    simp [FiniteCut.cutTrace]
  have hOpen : FiniteCut.cutOpen Γ {c} = (OrbitSurface.projection Γ ⁻¹' Classes.trace Γ c)ᶜ := by
    rw [FiniteCut.cutOpen,FiniteCut.upstairsCut,hT]
  have hzO : z ∈ FiniteCut.cutOpen Γ {c} := hOpen.symm ▸ hZ
  rw [refined_interior_cutComponent Γ C hi hc hconv hgeo o ho hB c z hz hZ,←hOpen]
  let U := interior C ∩ FiniteCut.cutOpen Γ {c}
  let V := FiniteCut.cutComponent Γ {c} z
  let D := FiniteCut.pieceDomain Γ {c} z
  have hPre : IsPreconnected (interior C ∩ V) := by
    change IsPreconnected (interior C ∩ FiniteCut.cutComponent Γ {c} z)
    rw [← FiniteCut.pieceDomain_interior_eq_component Γ {c} z hzO,←interior_inter]
    apply CoreInterior.geodesic_convex_interior_preconnected
    apply FiniteCut.geodesicallyConvex_of_klein_convex
    rw [Set.image_inter WP.Geometry.HyperbolicGaussBonnet.klein_injective]
    exact (convex_klein_image C hconv).inter
      (convex_klein_image D (FiniteCut.pieceDomain_geodesicallyConvex Γ {c} z))
  change connectedComponentIn U z = interior C ∩ V
  refine Subset.antisymm ?_ (hPre.subset_connectedComponentIn
    ⟨hz,FiniteCut.mem_cutComponent Γ {c} z hzO⟩ (inter_subset_inter_right _ (FiniteCut.cutComponent_subset Γ {c} z)))
  intro x hx
  exact ⟨(connectedComponentIn_subset U z hx).1,
    connectedComponentIn_mono z inter_subset_right hx⟩

/-- The literal stabilizer of either refined side is the original marked
waist stabilizer. In particular the inherited root needs no complete
finite-area ambient shore and its funnel does not change its cusp group. -/
theorem refined_pieceGroup_eq_native
    (hB : IsCompact (boundary Γ C)) (c : Classes.Primitive Γ)
    (z : ℍ) (hz : z ∈ interior C) (hZ : OrbitSurface.projection Γ z ∉ Classes.trace Γ c) :
    FiniteCut.pieceGroup E (insert (PCL c) (seamClasses Γ C hi hc hconv hgeo o ho hB)) z =
      FiniteCut.pieceGroup Γ {c} z := by
  let := wallEvenSL_discrete Γ C hi hc hconv hgeo o ho
  let := wallEvenSL_free Γ C hi hc hconv hgeo o ho
  let F := seamClasses Γ C hi hc hconv hgeo o ho hB
  let F' := insert (PCL c) F
  have hT : FiniteCut.cutTrace Γ {c} = Classes.trace Γ c := by
    ext q
    simp [FiniteCut.cutTrace]
  have hOpen : FiniteCut.cutOpen Γ {c} = (OrbitSurface.projection Γ ⁻¹' Classes.trace Γ c)ᶜ := by
    rw [FiniteCut.cutOpen,FiniteCut.upstairsCut,hT]
  have hzV : z ∈ FiniteCut.cutComponent Γ {c} z :=
    FiniteCut.mem_cutComponent Γ {c} z (hOpen.symm ▸ hZ)
  have hComp : FiniteCut.cutComponent E F' z = interior C ∩ FiniteCut.cutComponent Γ {c} z :=
    refined_cutComponent_eq_native_inter Γ C hi hc hconv hgeo o ho hB c z hz hZ
  have hzR : z ∈ FiniteCut.cutComponent E F' z := hComp.symm ▸ ⟨hz,hzV⟩
  have hO := cutComponent_eq_interior Γ C hi hc hconv hgeo o ho hB
  change FiniteCut.pieceGroup E F' z = FiniteCut.pieceGroup Γ {c} z
  ext g
  constructor
  · rintro hG
    obtain ⟨a,ha,rfl⟩ := Subgroup.mem_map.mp hG
    have hA : (fun y : ℍ => a • y) '' FiniteCut.cutComponent E F' z =
      FiniteCut.cutComponent E F' z := ha
    have haR : a • z ∈ FiniteCut.cutComponent E F' z := hA ▸ mem_image_of_mem _ hzR
    have hBoth : a • z ∈ interior C ∩ FiniteCut.cutComponent Γ {c} z := hComp ▸ haR
    have hm : a ∈ FiniteCut.pieceStabilizer E F o :=
      FiniteCut.mem_pieceStabilizer_of_point E F o a z (hO.symm ▸ hz) (hO.symm ▸ hBoth.1)
    have haGroup : (a : SL(2,ℝ)) ∈ FiniteCut.pieceGroup E F o :=
      Subgroup.mem_map.mpr ⟨a,hm,rfl⟩
    have hMemEq := congrArg (fun H : Subgroup SL(2,ℝ) => a.val ∈ H)
      (pieceGroup_eq Γ C hi hc hconv hgeo o ho hB)
    have hΓ : (a : SL(2,ℝ)) ∈ Γ := Eq.mp hMemEq haGroup
    let a₀ : Γ := ⟨a,hΓ⟩
    have hM := FiniteCut.mem_pieceStabilizer_of_point Γ {c} z a₀ z hzV hBoth.2
    exact Subgroup.mem_map.mpr ⟨a₀,hM,rfl⟩
  · rintro hG
    obtain ⟨a,ha,rfl⟩ := Subgroup.mem_map.mp hG
    let a₀ := wallEvenSLInclusion Γ C o ho a
    have hA : (fun y : ℍ => a • y) '' FiniteCut.cutComponent Γ {c} z =
      FiniteCut.cutComponent Γ {c} z := ha
    have haV : a • z ∈ FiniteCut.cutComponent Γ {c} z := hA ▸ mem_image_of_mem _ hzV
    have haC : (a : SL(2,ℝ)) • z ∈ interior C := invariant_interior_smul Γ C hi a z hz
    have haR : a₀ • z ∈ FiniteCut.cutComponent E F' z := by
      rw [hComp]
      change (a₀ : SL(2,ℝ)) • z ∈ _
      rw [wallEvenSLInclusion_matrix Γ C o ho a]
      exact ⟨haC,haV⟩
    exact Subgroup.mem_map.mpr ⟨a₀,FiniteCut.mem_pieceStabilizer_of_point E F' z a₀ z hzR haR,
      wallEvenSLInclusion_matrix Γ C o ho a⟩

end WP.V5.Stage1.CoreDoubleSeam
