import Papers.WP.Proof.Geometry.ActualEvenPointMaps

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped UpperHalfPlane MatrixGroups Topology
open Set Metric

namespace WP.Geometry.HyperbolicModel.ConvexDomain

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
variable (C : Set ℍ) (o : ℍ) (ho : o ∈ interior C)
variable (hi : Invariant Γ C) (hc : IsClosed C) (hconv : GeodesicallyConvex C)
    (hgeo : LocallyGeodesicBoundary C)

/-- Exact cross distance in the actual even quotient, using the SAME entire physical boundary. -/
theorem wallMaps_cross_distance (i : BoundaryWall C) [Nonempty (boundary Γ C)]
    (p q : Space Γ C) :
    letI := wallEvenSL_discrete Γ C hi hc hconv hgeo o ho
    dist (wallLeftMap Γ C o ho p) (wallRightMap Γ C o ho i q) =
      ⨅ b : boundary Γ C, dist p b.val + dist q b.val := by
  let := wallEvenSL_discrete Γ C hi hc hconv hgeo o ho
  have hL : Isometry (wallLeftMap Γ C o ho) :=
    wallOrbitMap_isometry Γ C o ho hi hc hconv hgeo 1 _
  have hR : Isometry (wallRightMap Γ C o ho i) :=
    wallOrbitMap_isometry Γ C o ho hi hc hconv hgeo (wallReflection C o ho i) _
  apply le_antisymm
  · apply le_ciInf
    intro b
    calc
      _ ≤ dist (wallLeftMap Γ C o ho p) (wallLeftMap Γ C o ho b.val) +
          dist (wallLeftMap Γ C o ho b.val) (wallRightMap Γ C o ho i q) :=
        dist_triangle _ _ _
      _ = dist p b.val + dist q b.val := by
        rw [hL.dist_eq, wallMaps_boundary Γ C o ho hi hgeo i b.val b.property,
          hR.dist_eq, dist_comm b.val q]
  · obtain ⟨x, rfl⟩ := restrictedProjection_surjective Γ C p
    obtain ⟨y, rfl⟩ := restrictedProjection_surjective Γ C q
    rw [wallLeftMap_restricted, wallRightMap_restricted]
    obtain ⟨δ, hδ⟩ := OrbitSurface.exists_dist_projection_eq (wallEvenSL Γ C o ho)
      x.val (wallReflection C o ho i • y.val)
    let A := Matrix.SpecialLinearGroup.mapGL ℝ (δ : SL(2, ℝ)) * wallReflection C o ho i
    have hA : A ∈ wallGeneratedGroup Γ C o ho :=
      (wallGeneratedGroup Γ C o ho).mul_mem δ.property
        (Subgroup.subset_closure (Or.inl ⟨i, rfl⟩))
    have hd : A.det = -1 := by
      simp only [A, map_mul, Matrix.SpecialLinearGroup.det_mapGL, one_mul,
        wallReflection, reflectionLift_det]
    obtain ⟨j, γ, hsingle⟩ := wallGenerated_odd_single_distance_lower Γ C hi hc
      hconv hgeo o ho A hA hd x.val y.val x.property y.property
    have hyC : γ • y.val ∈ C := hi γ y.val y.property
    have hxside : x.val ∈ frameHalfspace (wallFrame C o ho j) false :=
      wall_inside_nonneg C hconv o ho j x.val x.property
    have hyside : γ • y.val ∈ frameHalfspace (wallFrame C o ho j) false :=
      wall_inside_nonneg C hconv o ho j (γ • y.val) hyC
    obtain ⟨w, hw, hsum, _hbound⟩ := same_halfspace_reflected_distance
      (wallFrame C o ho j) false x.val (γ • y.val) hxside hyside
    have hwfront : w ∈ frontier C := j.property.choose_spec.2
      ((wallFrame_spec C o ho j).1 ▸ hw)
    let b : Space Γ C := restrictedProjection Γ C ⟨w, hc.frontier_subset hwfront⟩
    have hb : b ∈ boundary Γ C := by
      change w ∈ OrbitSurface.projection Γ ⁻¹' frontier (imageDomain Γ C)
      rw [preimage_frontier Γ C hi]
      exact hwfront
    have hcost : dist (restrictedProjection Γ C x) b +
        dist (restrictedProjection Γ C y) b ≤ dist x.val (A • y.val) := by
      have h₁ : dist (restrictedProjection Γ C x) b ≤ dist x.val w :=
        OrbitSurface.dist_projection_le Γ x.val w
      have h₂ : dist (restrictedProjection Γ C y) b ≤ dist (γ • y.val) w := by
        change dist (OrbitSurface.projection Γ y.val) (OrbitSurface.projection Γ w) ≤ _
        rw [← OrbitSurface.projection_smul Γ γ y.val]
        exact OrbitSurface.dist_projection_le Γ (γ • y.val) w
      calc
        _ ≤ dist x.val w + dist (γ • y.val) w := add_le_add h₁ h₂
        _ = dist x.val (wallReflection C o ho j • (γ • y.val)) := by
          simpa only [wallReflection, reflectionLift_action] using hsum
        _ ≤ _ := hsingle
    have hbounded : BddBelow (range (fun b : boundary Γ C =>
        dist (restrictedProjection Γ C x) b.val + dist (restrictedProjection Γ C y) b.val)) :=
      ⟨0, by rintro _ ⟨b, rfl⟩; positivity⟩
    calc
      _ ≤ dist (restrictedProjection Γ C x) b + dist (restrictedProjection Γ C y) b :=
        ciInf_le hbounded ⟨b, hb⟩
      _ ≤ dist x.val (A • y.val) := hcost
      _ = _ := by
        simpa only [A, mul_smul, MulAction.compHom_smul_def, Subgroup.smul_def] using hδ.symm

variable [Nonempty (boundary Γ C)]

local notation "D" => Metric.GlueSpace (Φ := (Subtype.val : boundary Γ C → Space Γ C))
  (Ψ := (Subtype.val : boundary Γ C → Space Γ C)) isometry_subtype_coe isometry_subtype_coe
local notation "L" => Metric.toGlueL (Φ := (Subtype.val : boundary Γ C → Space Γ C))
  (Ψ := (Subtype.val : boundary Γ C → Space Γ C)) isometry_subtype_coe isometry_subtype_coe
local notation "R" => Metric.toGlueR (Φ := (Subtype.val : boundary Γ C → Space Γ C))
  (Ψ := (Subtype.val : boundary Γ C → Space Γ C)) isometry_subtype_coe isometry_subtype_coe

/-- The genuine sum of the two actual point maps preserves the original gluing premetric. -/
theorem wallSumMap_isometry (i : BoundaryWall C) :
    letI := wallEvenSL_discrete Γ C hi hc hconv hgeo o ho
    letI := Metric.gluePremetric (Φ := (Subtype.val : boundary Γ C → Space Γ C))
      (Ψ := (Subtype.val : boundary Γ C → Space Γ C))
      isometry_subtype_coe isometry_subtype_coe
    Isometry (Sum.elim (wallLeftMap Γ C o ho) (wallRightMap Γ C o ho i)) := by
  let := wallEvenSL_discrete Γ C hi hc hconv hgeo o ho
  let := Metric.gluePremetric (Φ := (Subtype.val : boundary Γ C → Space Γ C))
    (Ψ := (Subtype.val : boundary Γ C → Space Γ C))
    isometry_subtype_coe isometry_subtype_coe
  have hL : Isometry (wallLeftMap Γ C o ho) :=
    wallOrbitMap_isometry Γ C o ho hi hc hconv hgeo 1 _
  have hR : Isometry (wallRightMap Γ C o ho i) :=
    wallOrbitMap_isometry Γ C o ho hi hc hconv hgeo (wallReflection C o ho i) _
  apply Isometry.of_dist_eq
  intro x y
  cases x with
  | inl p =>
    cases y with
    | inl q => exact hL.dist_eq p q
    | inr q =>
      change dist (wallLeftMap Γ C o ho p) (wallRightMap Γ C o ho i q) =
        (⨅ b : boundary Γ C, dist p b.val + dist q b.val) + 0
      rw [add_zero]
      exact wallMaps_cross_distance Γ C o ho hi hc hconv hgeo i p q
  | inr p =>
    cases y with
    | inl q =>
      rw [dist_comm]
      change dist (wallLeftMap Γ C o ho q) (wallRightMap Γ C o ho i p) =
        (⨅ b : boundary Γ C, dist q b.val + dist p b.val) + 0
      rw [add_zero]
      exact wallMaps_cross_distance Γ C o ho hi hc hconv hgeo i q p
    | inr q => exact hR.dist_eq p q

/-- The actual sum map descended through the SAME metric separation quotient. -/
def wallDoubleMap (i : BoundaryWall C) : D → OrbitSurface (wallEvenSL Γ C o ho) := by
  letI := wallEvenSL_discrete Γ C hi hc hconv hgeo o ho
  letI := Metric.gluePremetric (Φ := (Subtype.val : boundary Γ C → Space Γ C))
    (Ψ := (Subtype.val : boundary Γ C → Space Γ C))
    isometry_subtype_coe isometry_subtype_coe
  letI : UniformSpace (Space Γ C ⊕ Space Γ C) :=
    (Metric.gluePremetric (Φ := (Subtype.val : boundary Γ C → Space Γ C))
      (Ψ := (Subtype.val : boundary Γ C → Space Γ C))
      isometry_subtype_coe isometry_subtype_coe).toUniformSpace
  letI : TopologicalSpace (Space Γ C ⊕ Space Γ C) :=
    (Metric.gluePremetric (Φ := (Subtype.val : boundary Γ C → Space Γ C))
      (Ψ := (Subtype.val : boundary Γ C → Space Γ C))
      isometry_subtype_coe isometry_subtype_coe).toUniformSpace.toTopologicalSpace
  exact SeparationQuotient.lift
    (Sum.elim (wallLeftMap Γ C o ho) (wallRightMap Γ C o ho i))
    (fun _ _ h => (h.map
      (wallSumMap_isometry Γ C o ho hi hc hconv hgeo i).continuous).eq)

theorem wallDoubleMap_sides (i : BoundaryWall C) :
    (∀ p : Space Γ C,
      wallDoubleMap Γ C o ho hi hc hconv hgeo i (L p) = wallLeftMap Γ C o ho p) ∧
    (∀ p : Space Γ C,
      wallDoubleMap Γ C o ho hi hc hconv hgeo i (R p) = wallRightMap Γ C o ho i p) :=
  ⟨fun _ => rfl, fun _ => rfl⟩

theorem wallDoubleMap_isometry (i : BoundaryWall C) :
    letI := wallEvenSL_discrete Γ C hi hc hconv hgeo o ho
    Isometry (wallDoubleMap Γ C o ho hi hc hconv hgeo i) := by
  let := wallEvenSL_discrete Γ C hi hc hconv hgeo o ho
  let := Metric.gluePremetric (Φ := (Subtype.val : boundary Γ C → Space Γ C))
    (Ψ := (Subtype.val : boundary Γ C → Space Γ C))
    isometry_subtype_coe isometry_subtype_coe
  apply Isometry.of_dist_eq
  intro p q
  refine Quotient.inductionOn₂ p q ?_
  intro x y
  exact (wallSumMap_isometry Γ C o ho hi hc hconv hgeo i).dist_eq x y

theorem wallDoubleMap_surjective (i : BoundaryWall C) :
    Function.Surjective (wallDoubleMap Γ C o ho hi hc hconv hgeo i) := by
  intro p
  have hp : p ∈ range (wallLeftMap Γ C o ho) ∪ range (wallRightMap Γ C o ho i) := by
    rw [wallMaps_whole_cover Γ C o ho hi hc hconv hgeo i]
    trivial
  rcases hp with ⟨x, rfl⟩ | ⟨x, rfl⟩
  · exact ⟨L x, rfl⟩
  · exact ⟨R x, rfl⟩

/-- Whole equivalence with the actual canonical E orbit metric. -/
def wallDoubleEquiv (i : BoundaryWall C) :
    letI := wallEvenSL_discrete Γ C hi hc hconv hgeo o ho
    D ≃ᵢ OrbitSurface (wallEvenSL Γ C o ho) := by
  letI := wallEvenSL_discrete Γ C hi hc hconv hgeo o ho
  exact {
    toEquiv := Equiv.ofBijective (wallDoubleMap Γ C o ho hi hc hconv hgeo i)
      ⟨(wallDoubleMap_isometry Γ C o ho hi hc hconv hgeo i).injective,
        wallDoubleMap_surjective Γ C o ho hi hc hconv hgeo i⟩
    isometry_toFun := wallDoubleMap_isometry Γ C o ho hi hc hconv hgeo i }

theorem wallDoubleEquiv_whole_forward (i : BoundaryWall C) :
    letI := wallEvenSL_discrete Γ C hi hc hconv hgeo o ho
    (fun p : D => wallDoubleEquiv Γ C o ho hi hc hconv hgeo i p) =
      wallDoubleMap Γ C o ho hi hc hconv hgeo i := rfl

theorem wallDoubleEquiv_inverse_graph (i : BoundaryWall C) (p : D)
    (y : OrbitSurface (wallEvenSL Γ C o ho)) :
    letI := wallEvenSL_discrete Γ C hi hc hconv hgeo o ho
    (wallDoubleEquiv Γ C o ho hi hc hconv hgeo i).symm y = p ↔
      wallDoubleMap Γ C o ho hi hc hconv hgeo i p = y := by
  let := wallEvenSL_discrete Γ C hi hc hconv hgeo o ho
  exact (wallDoubleEquiv Γ C o ho hi hc hconv hgeo i).symm_apply_eq.trans eq_comm

omit [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] [Nonempty (boundary Γ C)] in
include hi hgeo in
theorem exists_wall_of_boundary_nonempty (hB : (boundary Γ C).Nonempty) :
    Nonempty (BoundaryWall C) := by
  obtain ⟨p, hp⟩ := hB
  obtain ⟨x, rfl⟩ := restrictedProjection_surjective Γ C p
  have hx : x.val ∈ frontier C := by
    change x.val ∈ OrbitSurface.projection Γ ⁻¹' frontier (imageDomain Γ C) at hp
    rwa [preimage_frontier Γ C hi] at hp
  have hxU : x.val ∈ ⋃ i : BoundaryWall C, i.val :=
    (boundaryWall_union C hgeo).symm ▸ hx
  obtain ⟨i, _hi⟩ := mem_iUnion.mp hxU
  exact ⟨i⟩

omit [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] [Nonempty (boundary Γ C)] in
include hi hc hconv hgeo in
/-- Empty actual boundary forces the whole original chamber and no enlarged even group. -/
theorem wallEmptyBoundary (hB : boundary Γ C = ∅) :
    C = univ ∧ wallEvenSL Γ C o ho = Γ := by
  have hfront : frontier C = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro x hx
    let p : Space Γ C := restrictedProjection Γ C ⟨x, hc.frontier_subset hx⟩
    have hp : p ∈ boundary Γ C := by
      change x ∈ OrbitSurface.projection Γ ⁻¹' frontier (imageDomain Γ C)
      rwa [preimage_frontier Γ C hi]
    exact Set.notMem_empty p (hB ▸ hp)
  have hwhole : C = univ := by
    rcases frontier_eq_empty_iff.mp hfront with he | he
    · exact (Set.notMem_empty o (he ▸ interior_subset ho)).elim
    · exact he
  refine ⟨hwhole, le_antisymm ?_ (wallEvenSL_contains Γ C o ho)⟩
  intro δ hδ
  obtain ⟨γ, hγ⟩ := wallGenerated_even_overlap Γ C hi hc hconv hgeo o ho
    (Matrix.SpecialLinearGroup.mapGL ℝ δ) hδ (Matrix.SpecialLinearGroup.det_mapGL δ)
    o (interior_subset ho) (hwhole.symm ▸ mem_univ _)
  have he : δ = (γ : SL(2, ℝ)) := Matrix.SpecialLinearGroup.mapGL_injective hγ
  rw [he]
  exact γ.property

omit [Nonempty (boundary Γ C)] in
/-- Honest identity branch on the same original points, without choosing any wall. -/
def wallEmptyEquiv (hB : boundary Γ C = ∅) :
    letI := wallEvenSL_discrete Γ C hi hc hconv hgeo o ho
    Space Γ C ≃ᵢ OrbitSurface (wallEvenSL Γ C o ho) := by
  letI := wallEvenSL_discrete Γ C hi hc hconv hgeo o ho
  have hwhole := (wallEmptyBoundary Γ C o ho hi hc hconv hgeo hB).1
  have hsurj : Function.Surjective (wallLeftMap Γ C o ho) := by
    intro p
    obtain ⟨x, rfl⟩ := OrbitSurface.projection_surjective (wallEvenSL Γ C o ho) p
    exact ⟨restrictedProjection Γ C ⟨x, hwhole.symm ▸ mem_univ _⟩,
      wallLeftMap_restricted Γ C o ho _⟩
  have hL : Isometry (wallLeftMap Γ C o ho) :=
    wallOrbitMap_isometry Γ C o ho hi hc hconv hgeo 1 (wallGeneratedGroup Γ C o ho).one_mem
  exact {
    toEquiv := Equiv.ofBijective (wallLeftMap Γ C o ho) ⟨hL.injective, hsurj⟩
    isometry_toFun := hL }

omit [Nonempty (boundary Γ C)] in
theorem wallEmptyEquiv_whole_forward (hB : boundary Γ C = ∅) :
    letI := wallEvenSL_discrete Γ C hi hc hconv hgeo o ho
    (fun p : Space Γ C => wallEmptyEquiv Γ C o ho hi hc hconv hgeo hB p) =
      wallLeftMap Γ C o ho := rfl

end WP.Geometry.HyperbolicModel.ConvexDomain

namespace WP.Geometry.HyperbolicModel.FiniteCut

open ConvexDomain PrimitiveAxisBridge
variable (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]

/-- Original finite-cut data identify the SAME metric double and actual E quotient. -/
theorem exists_actual_finiteCut_even_metric_double (hf : OrbitSurface.area Δ univ ≠ ⊤)
    (F : Finset (Classes.Primitive Δ))
    (hs : ∀ c ∈ F, Set.InjOn
      (OrbitSurface.projection Δ ∘ (Classes.representative Δ c).axis) (Ico 0 (Classes.length Δ c)))
    (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Δ c) (Classes.trace Δ d))
    (z : ℍ) (hz : z ∈ cutOpen Δ F)
    (hB : (boundary (pieceGroup Δ F z) (pieceDomain Δ F z)).Nonempty) :
    ∃ ho : z ∈ interior (pieceDomain Δ F z), ∃ i : BoundaryWall (pieceDomain Δ F z),
      let C := pieceDomain Δ F z
      let Γ := pieceGroup Δ F z
      let Q := finiteCutQuotientSurface Δ hf F hs hd z hz
      let E := wallEvenSL Γ C z ho
      letI := wallEvenSL_discrete Γ C (pieceDomain_invariant Δ F z) (pieceDomain_closed Δ F z)
        (pieceDomain_geodesicallyConvex Δ F z) (pieceDomain_locallyGeodesicBoundary Δ F hs hd z hz)
        z ho
      ∃ e : finiteCutMetricDouble Δ F z hB ≃ᵢ OrbitSurface E,
        (∀ p : Q.Point, e (finiteCutDoubleLeft Δ F z hB p) = wallLeftMap Γ C z ho p) ∧
        (∀ p : Q.Point, e (finiteCutDoubleRight Δ F z hB p) = wallRightMap Γ C z ho i p) ∧
        (∀ p q : Q.Point, wallLeftMap Γ C z ho p = wallRightMap Γ C z ho i q ↔
          p = q ∧ p ∈ boundary Γ C) ∧
        (∀ p q : Q.Point, dist (wallLeftMap Γ C z ho p) (wallRightMap Γ C z ho i q) =
          ⨅ b : boundary Γ C, dist p b.val + dist q b.val) ∧
        (∀ u ∈ C, e (finiteCutDoubleLeft Δ F z hB (Q.project u)) =
            OrbitSurface.projection E u ∧
          e (finiteCutDoubleRight Δ F z hB (Q.project u)) =
            OrbitSurface.projection E (wallReflection C z ho i • u)) ∧
        (∀ w y, e.symm y = w ↔ e w = y) := by
  have ho : z ∈ interior (pieceDomain Δ F z) := by
    rw [pieceDomain_interior_eq_component Δ F z hz]
    exact mem_cutComponent Δ F z hz
  have hi := pieceDomain_invariant Δ F z
  have hc := pieceDomain_closed Δ F z
  have hconv := pieceDomain_geodesicallyConvex Δ F z
  have hgeo := pieceDomain_locallyGeodesicBoundary Δ F hs hd z hz
  obtain ⟨i⟩ := exists_wall_of_boundary_nonempty (pieceGroup Δ F z) (pieceDomain Δ F z)
    hi hgeo hB
  refine ⟨ho, i, ?_⟩
  let := wallEvenSL_discrete (pieceGroup Δ F z) (pieceDomain Δ F z) hi hc hconv hgeo z ho
  let : Nonempty (boundary (pieceGroup Δ F z) (pieceDomain Δ F z)) := hB.to_subtype
  let e := wallDoubleEquiv (pieceGroup Δ F z) (pieceDomain Δ F z) z ho hi hc hconv hgeo i
  have hsides := wallDoubleMap_sides (pieceGroup Δ F z) (pieceDomain Δ F z)
    z ho hi hc hconv hgeo i
  refine ⟨e, hsides.1, hsides.2, ?_,
    wallMaps_cross_distance (pieceGroup Δ F z) (pieceDomain Δ F z)
      z ho hi hc hconv hgeo i, ?_, ?_⟩
  · intro p q
    change e (finiteCutDoubleLeft Δ F z hB p) = e (finiteCutDoubleRight Δ F z hB q) ↔ _
    rw [e.injective.eq_iff]
    exact WP.Geometry.MetricDouble.left_eq_right_iff _
      (finiteCut_physicalBoundary_closed Δ F z) p q
  · intro u hu
    constructor
    · change wallOrbitLift (pieceGroup Δ F z) (pieceDomain Δ F z) z ho 1
        (wallGeneratedGroup _ _ _ _).one_mem
        ((finiteCutQuotientSurface Δ hf F hs hd z hz).project u).val = _
      rw [finiteCutQuotientSurface_project_value Δ hf F hs hd z hz u hu]
      change OrbitSurface.projection _ (1 • u) = _
      rw [one_smul]
    · change wallOrbitLift (pieceGroup Δ F z) (pieceDomain Δ F z) z ho
        (wallReflection _ _ _ i) (Subgroup.subset_closure (Or.inl ⟨i, rfl⟩))
        ((finiteCutQuotientSurface Δ hf F hs hd z hz).project u).val = _
      rw [finiteCutQuotientSurface_project_value Δ hf F hs hd z hz u hu]
      rfl
  · intro w y
    exact e.symm_apply_eq.trans eq_comm

end WP.Geometry.HyperbolicModel.FiniteCut
