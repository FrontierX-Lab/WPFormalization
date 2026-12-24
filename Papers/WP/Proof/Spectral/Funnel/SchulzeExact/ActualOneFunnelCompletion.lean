import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.ActualOneFunnelAnnuli
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.CompletedPuncturedDisk
import Papers.WP.Proof.Spectral.Funnel.NativePantsTopology.ActualCorePantsTopology

/-! The original single physical funnel completes its actual bordered core
to the original three-ended open pants. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set
open scoped MatrixGroups UpperHalfPlane Topology ENNReal

namespace WP.V5.Spectral.SchulzeExact

open WP.Geometry.HyperbolicModel ConvexDomain Axial PrimitiveAxisBridge
open WP.External.PantsCluster WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Stage1.CoreDoubleSeam WP.V5.Stage1.CompactCoreBoundary
open WP.V5.Local.FN WP.Topology

/-- The actual original closed exterior cylinder extends the chart of the
same finite-area physical core. -/
theorem actual_complete_one_funnel_pants_of_core_topology
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (C : Set ℍ) (hInv : Invariant Γ C) (hc : IsClosed C) (hconv : GeodesicallyConvex C)
    (hgeo : LocallyGeodesicBoundary C) (o : ℍ) (ho : o ∈ interior C)
    (hB : IsCompact (boundary Γ C)) (hArea : OrbitSurface.area Γ (imageDomain Γ C) ≠ ⊤)
    (hOne : Nat.card (ConnectedComponents (boundary Γ C)) = 1)
    (hPants : HasPantsTopology (borderedGeometry Γ C hInv hc hconv hgeo o ho hB hArea)) :
    Nonempty (OrbitSurface Γ ≃ₜ PantsInterior) := by
  let : Subsingleton (ConnectedComponents (boundary Γ C)) :=
    (Nat.card_eq_one_iff_unique.mp hOne).1
  let : Nonempty (ConnectedComponents (boundary Γ C)) :=
    (Nat.card_eq_one_iff_unique.mp hOne).2
  obtain ⟨p⟩ := ConnectedComponents.nonempty_iff_nonempty.mp
    (inferInstance : Nonempty (ConnectedComponents (boundary Γ C)))
  obtain ⟨x,_⟩ := (boundaryProjection_openQuotient Γ C hInv hc).surjective p
  obtain ⟨P,_,hP⟩ := normalized_complete_boundary C hgeo x.val x.property
  let i : BoundaryWall C := ⟨range (conjugateAxis P),P,rfl,hP⟩
  obtain ⟨u,hu⟩ := exists_boundary_primitiveAxis_of_boundaryCompact Γ C hInv hc hgeo hB P hP
  obtain ⟨hD,E,hE⟩ := actual_wallOutside_closed_cylinder C o ho Γ hInv hc hconv hgeo i u (congrArg Set.range hu)
  let d := (((deckEquiv Γ).symm u.deck : Γ) : SL(2, ℝ))
  let W := wallOutside C o ho i
  let U := OrbitSurface.projection Γ '' closure W
  let π := OrbitSurface.projection Γ
  let K := imageDomain Γ C
  have hOnWall (z : closure W) : z.val ∈ C ↔ z.val ∈ i.val := by
    constructor
    · intro hz
      have h := (closure_wallOutside C o ho i).subset z.property
      exact h.resolve_left (fun hW => disjoint_left.mp (wallOutside_disjoint_domain C hconv o ho i) hW hz)
    · exact fun hz => hc.frontier_subset (hP hz)
  have hCover := image_wallOutside_eq_of_single_core_boundary Γ C hInv hc hconv hgeo o ho hOne i
  let S : ClosedCylinderEnds K (fun _ : Unit => AddCircle (translationLength d)) := {
    ends _ := U
    closed _ := projected_closed_wallOutside_isClosed Γ C hInv hconv o ho hc hgeo i
    disjoint := by intro j k h; exact (h (Subsingleton.elim j k)).elim
    covers := by
      apply eq_univ_of_forall
      intro q
      by_cases hq : q ∈ K
      · exact Or.inl hq
      · have hqW : q ∈ π '' W := hCover.symm ▸ hq
        exact Or.inr (mem_iUnion.mpr ⟨(), image_mono subset_closure hqW⟩)
    chart _ := E
    zero_iff _ q := by
      obtain ⟨q, z, hz, rfl⟩ := q
      have hf := (hE ⟨z,hz⟩).1
      change π z ∈ K ↔ _
      rw [← mem_preimage, preimage_imageDomain Γ C hInv]
      exact (hOnWall ⟨z,hz⟩).trans hf.symm }
  have hAttach (q : K) : q.val ∈ U ↔ q ∈ boundary Γ C := by
    constructor
    · rintro ⟨z,hz,he⟩
      have hzC : z ∈ C := by
        rw [← preimage_imageDomain Γ C hInv]
        change OrbitSurface.projection Γ z ∈ K
        rw [he]
        exact q.property
      change q.val ∈ frontier K
      rw [← he, ← mem_preimage, preimage_frontier Γ C hInv]
      exact hP ((hOnWall ⟨z,hz⟩).mp hzC)
    · intro hq
      let z := boundaryProjection Γ C hInv hc ⟨conjugateAxis P 0,hP (mem_range_self 0)⟩
      have hz := (boundaryLineTrace_mem_iff Γ C hInv hc P hP z).mpr ⟨0,rfl⟩
      have hComp := boundaryLineTrace_eq_component Γ C hInv hc hgeo P hP z hz
      have hSame : connectedComponent z = connectedComponent (⟨q,hq⟩ : boundary Γ C) :=
        (ConnectedComponents.coe_eq_coe).mp (Subsingleton.elim _ _)
      have hMember : (⟨q,hq⟩ : boundary Γ C) ∈ boundaryLineTrace Γ C hInv hc P := by
        rw [hComp,hSame]
        exact mem_connectedComponent
      obtain ⟨t,ht⟩ := (boundaryLineTrace_mem_iff Γ C hInv hc P hP ⟨q,hq⟩).mp hMember
      refine ⟨conjugateAxis P t, ?_, ht⟩
      rw [closure_wallOutside C o ho i]
      exact Or.inr (mem_range_self t)
  let Q := ConvexDomain.quotientSurface Γ C hInv hc hconv ⟨o,ho⟩ hgeo hArea
  let Chart (Y : QuotientSurface.{0}) : Prop :=
    ∃ e : Y.Point ≃ₜ TwicePuncturedDisk, ∀ q, q ∈ Y.project '' frontier Y.domain ↔ ‖(e q).val‖ = 1
  have hChart : Chart (borderedGeometry Γ C hInv hc hconv hgeo o ho hB hArea).surface := hPants
  rw [borderedGeometry_surface Γ C hInv hc hconv hgeo o ho hB hArea] at hChart
  obtain ⟨e,he⟩ : Chart Q := hChart
  have hIntrinsic (q : K) : q ∈ Q.project '' frontier Q.domain ↔ q ∈ boundary Γ C := by
    constructor
    · rintro ⟨z,hz,hzq⟩
      change z ∈ frontier C at hz
      change q.val ∈ frontier K
      have h := congrArg Subtype.val hzq
      rw [quotientSurface_projection_value Γ C hInv hc hconv ⟨o,ho⟩ hgeo hArea z
        (hc.frontier_subset hz)] at h
      rw [← h, ← mem_preimage, preimage_frontier Γ C hInv]
      exact hz
    · intro hq
      obtain ⟨z,hz,hzq⟩ := q.property
      refine ⟨z,?_,Subtype.ext ?_⟩
      · change z ∈ frontier C
        rw [← preimage_frontier Γ C hInv]
        change OrbitSurface.projection Γ z ∈ frontier K
        rw [hzq]
        exact hq
      · exact (quotientSurface_projection_value Γ C hInv hc hconv ⟨o,ho⟩ hgeo hArea z hz).trans hzq
  exact completedTwicePuncturedDisk_homeomorph S (imageDomain_closed Γ C hInv hc) e
    (fun q => (hAttach q).trans ((hIntrinsic q).symm.trans (he q)))

end WP.V5.Spectral.SchulzeExact
