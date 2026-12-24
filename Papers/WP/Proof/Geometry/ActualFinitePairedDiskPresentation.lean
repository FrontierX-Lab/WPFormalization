import Papers.WP.Proof.Geometry.ActualStandardDiskParameters

set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped UpperHalfPlane MatrixGroups Topology
open Set Metric Relation _root_.Topology

namespace WP.Topology.StandardPolygonDisk

/-- Finite paired-side data alone determine this relation. Physical sides are not folded. -/
def pairedDiskRelation (n : ℕ) (S : Finset (Fin n)) (τ : Equiv.Perm (Fin n))
    (x y : closedBall (0 : ℂ) 1) : Prop :=
  ∃ i, i ∈ S ∧ ∃ t : unitInterval,
    x = standardDiskArc n i t ∧ y = standardDiskArc n (τ i) (unitInterval.symm t)

/-- The actual quotient of the standard closed disk by the finite seam identifications. -/
def PairedDisk (n : ℕ) (S : Finset (Fin n)) (τ : Equiv.Perm (Fin n)) :=
  Quot (pairedDiskRelation n S τ)

instance pairedStandardDiskTopologicalSpace (n : ℕ) (S : Finset (Fin n))
    (τ : Equiv.Perm (Fin n)) : TopologicalSpace (PairedDisk n S τ) :=
  inferInstanceAs (TopologicalSpace (Quot (pairedDiskRelation n S τ)))

instance pairedStandardDiskCompactSpace (n : ℕ) (S : Finset (Fin n))
    (τ : Equiv.Perm (Fin n)) : CompactSpace (PairedDisk n S τ) :=
  inferInstanceAs (CompactSpace (Quot (pairedDiskRelation n S τ)))

end WP.Topology.StandardPolygonDisk

namespace WP.Geometry.HyperbolicModel.ConvexDomain
open WP.Geometry.HyperbolicDirichlet WP.Geometry.HyperbolicGaussBonnet
open WP.Geometry.FiniteHalfspaces WP.Geometry.PlanarFaces WP.Topology
open WP.Topology.StandardPolygonDisk WP.Topology.PrescribedSphereExtension
open WP.Topology.RationalNativeGraph

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
variable (C : Set ℍ) (o : ℍ) (hInv : Invariant Γ C) (hc : IsClosed C)
variable {ι : Type*} [Fintype ι] (f : ι → ℂ →ᴬ[ℝ] ℝ)
variable (hcompact : IsCompact (affineRegion f))
variable (hmodel : klein '' fundamentalDomain Γ C o = affineRegion f)
variable (hcenter : klein o ∈ interior (affineRegion f))
variable (hconv : GeodesicallyConvex C) (ho : o ∈ interior C)
variable (hgeo : LocallyGeodesicBoundary C)

include hInv hc hconv ho hgeo hmodel in
lemma distinct_cyclic_same_projection_is_seam (i j : Fin (affineVertices f).card)
    (hne : i ≠ j)
    (he : cyclicProjectedIndex Γ C o f hcompact hcenter i =
      cyclicProjectedIndex Γ C o f hcompact hcenter j) :
    i ∈ actualSeamSet Γ C o f hcompact hcenter := by
  classical
  rw [mem_actualSeamSet]
  intro hp
  let d := cyclicProjectedIndex Γ C o f hcompact hcenter i
  have hcard := projected_face_fiber_exact_card Γ C o hInv hc hconv ho hgeo f hcompact hmodel d
  rw [ite_eq_left hp] at hcard
  let := (Nat.card_eq_one_iff_unique.mp hcard).1
  have ha : trueFaceProjectionIndex Γ C o f
      (cyclicTrueFace f hcompact (klein o) hcenter i) = d := rfl
  have hb : trueFaceProjectionIndex Γ C o f
      (cyclicTrueFace f hcompact (klein o) hcenter j) = d := he.symm
  have hj := congrArg Subtype.val (Subsingleton.elim
    (⟨_, ha⟩ : {a : TrueFace f // trueFaceProjectionIndex Γ C o f a = d}) ⟨_, hb⟩)
  exact hne (cyclicTrueFace_injective f hcompact (klein o) hcenter hj)

local notation "n" => Finset.card (affineVertices f)
local notation "S" => actualSeamSet Γ C o f hcompact hcenter
local notation "τ" => actualPartialMate Γ C o hInv hc hconv ho hgeo f hcompact hmodel hcenter
local notation "R" => pairedDiskRelation n S τ
local notation "a" => standardDiskArc n

include hInv hc hconv ho hgeo hmodel in
lemma seamStep_standard_vertices {i j : Fin n}
    (h : actualSeamVertexStep Γ C o f hcompact hcenter i j) :
    EqvGen R (a i 0) (a j 0) := by
  obtain ⟨p, q, hpq, hs, hp, hh⟩ := h
  have hpS : p ∈ S := (mem_actualSeamSet Γ C o f hcompact hcenter p).mpr hp
  have hq : q = τ p := actualPartialMate_unique Γ C o hInv hc hconv ho hgeo f hcompact hmodel
    hcenter p q hpS (Ne.symm hpq) hs.symm
  have hn : 0 < n := by
    have := three_le_affineVertices f hcompact (klein o) hcenter
    omega
  rcases hh with ⟨hi, hj⟩ | ⟨hi, hj⟩
  · subst i; subst j
    have hr : R (a p 0) (a q 1) := ⟨p, hpS, 0, rfl, by simp only [hq, unitInterval.symm_zero]⟩
    rw [standardDiskArc_endpoint n hn q] at hr
    exact EqvGen.rel _ _ hr
  · subst i; subst j
    have hr : R (a p 1) (a q 0) := ⟨p, hpS, 1, rfl, by simp only [hq, unitInterval.symm_one]⟩
    rw [standardDiskArc_endpoint n hn p] at hr
    exact EqvGen.rel _ _ hr

include hInv hc hconv ho hgeo hmodel in
lemma seamEqvGen_standard_vertices {i j : Fin n}
    (h : EqvGen (actualSeamVertexStep Γ C o f hcompact hcenter) i j) :
    EqvGen R (a i 0) (a j 0) := by
  induction h with
  | rel p q hpq =>
    exact seamStep_standard_vertices Γ C o hInv hc f hcompact hmodel hcenter hconv ho hgeo hpq
  | refl => exact EqvGen.refl _
  | symm _ _ _ ih => exact EqvGen.symm _ _ ih
  | trans _ _ _ _ _ hpq hqr => exact EqvGen.trans _ _ _ hpq hqr

variable (e : closedBall (0 : Fin 2 → ℝ) 1 ≃ₜ fundamentalDomain Γ C o)
variable (hF : ∀ x, (e x).val ∈ frontier (fundamentalDomain Γ C o) ↔ x.val ∈ sphere 0 1)

/-- The original projection after exactly the given affine correction and standard parameters. -/
def actualStandardDiskProjection (z : closedBall (0 : ℂ) 1) : Space Γ C :=
  fundamentalProjection Γ C o
    ((affineSideParameterHomeomorph Γ C o hInv hc f hcompact hmodel e hF).symm
      (actualStandardDiskHomeomorph Γ C o f hcompact hmodel hcenter e hF z))

omit [DiscreteTopology Γ] in
lemma actualStandardDiskProjection_continuous :
    Continuous (actualStandardDiskProjection Γ C o hInv hc f hcompact hmodel hcenter e hF) :=
  (continuous_fundamentalProjection Γ C o).comp
    ((affineSideParameterHomeomorph Γ C o hInv hc f hcompact hmodel e hF).symm.continuous.comp
      (actualStandardDiskHomeomorph Γ C o f hcompact hmodel hcenter e hF).continuous)

omit [DiscreteTopology Γ] in
lemma actualStandardDiskProjection_arc (i : Fin n) (t : unitInterval) :
    actualStandardDiskProjection Γ C o hInv hc f hcompact hmodel hcenter e hF (a i t) =
      actualNativeArc Γ C o f hcompact hmodel (cyclicProjectedIndex Γ C o f hcompact hcenter i)
        (turn (frontierReverse Γ C o hInv hc f hcompact hmodel
          (cyclicTrueFace f hcompact (klein o) hcenter i))
          (turn (cyclicNativeReverse f hcompact (klein o) hcenter i) t)) := by
  unfold actualStandardDiskProjection
  rw [actualStandardDiskHomeomorph_arc]
  exact affineSideParameter_projection_arc Γ C o hInv hc f hcompact hmodel e hF _ _

omit [DiscreteTopology Γ] in
lemma actualStandardDiskProjection_vertex (i : Fin n) :
    actualStandardDiskProjection Γ C o hInv hc f hcompact hmodel hcenter e hF (a i 0) =
      fundamentalProjection Γ C o (orderedFundamentalVertex Γ C o f hmodel hcenter i) := by
  unfold actualStandardDiskProjection
  rw [actualStandardDiskHomeomorph_arc, actualCyclicNativeArc_zero,
    affineSideParameter_symm_orderedVertex]

include hconv ho hgeo in
lemma pairedDiskRelation_projection {x y : closedBall (0 : ℂ) 1} (h : R x y) :
    actualStandardDiskProjection Γ C o hInv hc f hcompact hmodel hcenter e hF x =
      actualStandardDiskProjection Γ C o hInv hc f hcompact hmodel hcenter e hF y := by
  obtain ⟨i, hi, t, rfl, rfl⟩ := h
  unfold actualStandardDiskProjection
  rw [actualStandardDiskHomeomorph_arc, actualStandardDiskHomeomorph_arc]
  exact actualPartialMate_straightened_arc Γ C o hInv hc hconv ho hgeo f hcompact hmodel
    hcenter e hF i hi t

include hconv ho hgeo in
lemma eqvGenPairedDisk_projection {x y : closedBall (0 : ℂ) 1} (h : EqvGen R x y) :
    actualStandardDiskProjection Γ C o hInv hc f hcompact hmodel hcenter e hF x =
      actualStandardDiskProjection Γ C o hInv hc f hcompact hmodel hcenter e hF y := by
  induction h with
  | rel _ _ hpq =>
    exact pairedDiskRelation_projection Γ C o hInv hc f hcompact hmodel hcenter
      hconv ho hgeo e hF hpq
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ hpq hqr => exact hpq.trans hqr


include hconv ho hgeo in
lemma standardDiskProjection_open_fiber (i j : Fin n) (s t : unitInterval)
    (ht : 0 < (t : ℝ) ∧ (t : ℝ) < 1)
    (he : actualStandardDiskProjection Γ C o hInv hc f hcompact hmodel hcenter e hF (a i s) =
      actualStandardDiskProjection Γ C o hInv hc f hcompact hmodel hcenter e hF (a j t)) :
    (i = j ∧ s = t) ∨ (i ∈ S ∧ j = τ i ∧ t = unitInterval.symm s) := by
  rw [actualStandardDiskProjection_arc, actualStandardDiskProjection_arc] at he
  obtain ⟨hij, hst⟩ := actualNativeArc_fibers Γ C o f hcompact hmodel hInv hc _ _ _ _
    ((turn_mem_open _ _).mpr ((turn_mem_open _ _).mpr ht)) he
  by_cases hsame : i = j
  · subst j
    exact Or.inl ⟨rfl, turn_injective _ (turn_injective _ hst)⟩
  · have hi := distinct_cyclic_same_projection_is_seam Γ C o hInv hc f hcompact hmodel
      hcenter hconv ho hgeo i j hsame hij
    have hj := actualPartialMate_unique Γ C o hInv hc hconv ho hgeo f hcompact hmodel hcenter
      i j hi (Ne.symm hsame) hij.symm
    refine Or.inr ⟨hi, hj, ?_⟩
    subst j
    have hp := actualPartialMate_parameter Γ C o hInv hc hconv ho hgeo f hcompact hmodel
      hcenter i hi s
    exact turn_injective _ (turn_injective _ (hst.symm.trans hp))

include hconv ho hgeo in
lemma standardDiskProjection_open_eqvGen (i j : Fin n) (s t : unitInterval)
    (ht : 0 < (t : ℝ) ∧ (t : ℝ) < 1)
    (he : actualStandardDiskProjection Γ C o hInv hc f hcompact hmodel hcenter e hF (a i s) =
      actualStandardDiskProjection Γ C o hInv hc f hcompact hmodel hcenter e hF (a j t)) :
    EqvGen R (a i s) (a j t) := by
  rcases standardDiskProjection_open_fiber Γ C o hInv hc f hcompact hmodel hcenter
    hconv ho hgeo e hF i j s t ht he with ⟨rfl, rfl⟩ | ⟨hi, rfl, rfl⟩
  · exact EqvGen.refl _
  · exact EqvGen.rel _ _ ⟨i, hi, s, rfl, rfl⟩

include hconv ho hgeo in
lemma standardDiskProjection_vertices_eqvGen (i j : Fin n)
    (he : actualStandardDiskProjection Γ C o hInv hc f hcompact hmodel hcenter e hF (a i 0) =
      actualStandardDiskProjection Γ C o hInv hc f hcompact hmodel hcenter e hF (a j 0)) :
    EqvGen R (a i 0) (a j 0) := by
  rw [actualStandardDiskProjection_vertex, actualStandardDiskProjection_vertex] at he
  exact seamEqvGen_standard_vertices Γ C o hInv hc f hcompact hmodel hcenter hconv ho hgeo
    ((actual_vertex_projection_iff_eqvGen Γ C o hInv hc f hcompact hmodel hcenter
      hconv ho hgeo i j).mp he)

include hconv ho hgeo in
lemma standardDiskProjection_boundary_eqvGen (i j : Fin n) (s t : unitInterval)
    (he : actualStandardDiskProjection Γ C o hInv hc f hcompact hmodel hcenter e hF (a i s) =
      actualStandardDiskProjection Γ C o hInv hc f hcompact hmodel hcenter e hF (a j t)) :
    EqvGen R (a i s) (a j t) := by
  have hn : 0 < n := by
    have := three_le_affineVertices f hcompact (klein o) hcenter
    omega
  by_cases ht : 0 < (t : ℝ) ∧ (t : ℝ) < 1
  · exact standardDiskProjection_open_eqvGen Γ C o hInv hc f hcompact hmodel hcenter
      hconv ho hgeo e hF i j s t ht he
  by_cases hs : 0 < (s : ℝ) ∧ (s : ℝ) < 1
  · exact (standardDiskProjection_open_eqvGen Γ C o hInv hc f hcompact hmodel hcenter
      hconv ho hgeo e hF j i t s hs he.symm).symm
  have hs' : s = 0 ∨ s = 1 := by
    by_cases h : (s : ℝ) = 0
    · exact Or.inl (Subtype.ext h)
    · apply Or.inr
      apply Subtype.ext
      have hp := s.property
      have hpos : 0 < (s : ℝ) := lt_of_le_of_ne hp.1 (Ne.symm h)
      have hge : 1 ≤ (s : ℝ) := le_of_not_gt (fun hlt => hs ⟨hpos, hlt⟩)
      exact le_antisymm hp.2 hge
  have ht' : t = 0 ∨ t = 1 := by
    by_cases h : (t : ℝ) = 0
    · exact Or.inl (Subtype.ext h)
    · apply Or.inr
      apply Subtype.ext
      have hp := t.property
      have hpos : 0 < (t : ℝ) := lt_of_le_of_ne hp.1 (Ne.symm h)
      have hge : 1 ≤ (t : ℝ) := le_of_not_gt (fun hlt => ht ⟨hpos, hlt⟩)
      exact le_antisymm hp.2 hge
  rcases hs' with rfl | rfl <;> rcases ht' with rfl | rfl
  · exact standardDiskProjection_vertices_eqvGen Γ C o hInv hc f hcompact hmodel hcenter
      hconv ho hgeo e hF i j he
  · rw [standardDiskArc_endpoint n hn j] at he ⊢
    exact standardDiskProjection_vertices_eqvGen Γ C o hInv hc f hcompact hmodel hcenter
      hconv ho hgeo e hF i _ he
  · rw [standardDiskArc_endpoint n hn i] at he ⊢
    exact standardDiskProjection_vertices_eqvGen Γ C o hInv hc f hcompact hmodel hcenter
      hconv ho hgeo e hF _ j he
  · rw [standardDiskArc_endpoint n hn i, standardDiskArc_endpoint n hn j] at he ⊢
    exact standardDiskProjection_vertices_eqvGen Γ C o hInv hc f hcompact hmodel hcenter
      hconv ho hgeo e hF _ _ he

omit [DiscreteTopology Γ] in
lemma affineSideParameterHomeomorph_interior
    (hI : ∀ x, (e x).val ∈ interior (fundamentalDomain Γ C o) ↔ x.val ∈ ball 0 1)
    (z : fundamentalDomain Γ C o) :
    (affineSideParameterHomeomorph Γ C o hInv hc f hcompact hmodel e hF z).val ∈
      interior (fundamentalDomain Γ C o) ↔ z.val ∈ interior (fundamentalDomain Γ C o) := by
  change (e (closedBallExtension _ (e.symm z))).val ∈ _ ↔ _
  rw [hI]
  change radialMap _ (e.symm z).val ∈ ball 0 1 ↔ _
  rw [mem_ball_zero_iff, norm_radialMap, ← mem_ball_zero_iff]
  simpa only [Homeomorph.apply_symm_apply] using (hI (e.symm z)).symm

variable (hI : ∀ x, (e x).val ∈ interior (fundamentalDomain Γ C o) ↔ x.val ∈ ball 0 1)

include hI hconv ho hgeo in
/-- All original Q-projection fibers are generated by the independent finite seam relation. -/
theorem actualStandardDiskProjection_fiber_iff (x y : closedBall (0 : ℂ) 1) :
    actualStandardDiskProjection Γ C o hInv hc f hcompact hmodel hcenter e hF x =
      actualStandardDiskProjection Γ C o hInv hc f hcompact hmodel hcenter e hF y ↔
      EqvGen R x y := by
  constructor
  · intro he
    let T := actualStandardDiskHomeomorph Γ C o f hcompact hmodel hcenter e hF
    let H := affineSideParameterHomeomorph Γ C o hInv hc f hcompact hmodel e hF
    have interior_unique (u v : closedBall (0 : ℂ) 1) (hu : u.val ∈ ball 0 1)
        (hp : actualStandardDiskProjection Γ C o hInv hc f hcompact hmodel hcenter e hF u =
          actualStandardDiskProjection Γ C o hInv hc f hcompact hmodel hcenter e hF v) : u = v := by
      have huT : (T u).val ∈ interior (fundamentalDomain Γ C o) :=
        (actualStandardDiskHomeomorph_interior Γ C o f hcompact hmodel hcenter e hF hI u).mpr hu
      have huH : (H.symm (T u)).val ∈ interior (fundamentalDomain Γ C o) := by
        have hh := affineSideParameterHomeomorph_interior Γ C o hInv hc f hcompact hmodel
          e hF hI (H.symm (T u))
        exact hh.mp (by simpa only [H, Homeomorph.apply_symm_apply] using huT)
      have hh : H.symm (T u) = H.symm (T v) := by
        apply Subtype.ext
        exact interior_dirichlet_projection_fiber Γ o _ _
          (interior_mono inter_subset_left huH) (H.symm (T v)).property.1
          (congrArg Subtype.val hp)
      exact T.injective (H.symm.injective hh)
    by_cases hx : x.val ∈ ball 0 1
    · exact (interior_unique x y hx he) ▸ EqvGen.refl _
    by_cases hy : y.val ∈ ball 0 1
    · exact (interior_unique y x hy he.symm).symm ▸ EqvGen.refl _
    have hxS : x.val ∈ sphere 0 1 := by
      rw [mem_sphere_zero_iff_norm]
      exact le_antisymm (mem_closedBall_zero_iff.mp x.property)
        (le_of_not_gt (by simpa only [mem_ball_zero_iff] using hx))
    have hyS : y.val ∈ sphere 0 1 := by
      rw [mem_sphere_zero_iff_norm]
      exact le_antisymm (mem_closedBall_zero_iff.mp y.property)
        (le_of_not_gt (by simpa only [mem_ball_zero_iff] using hy))
    have hn : 0 < n := by
      have := three_le_affineVertices f hcompact (klein o) hcenter
      omega
    obtain ⟨i, s, hi⟩ := standardDiskArc_cover n hn ⟨x.val, hxS⟩
    obtain ⟨j, t, hj⟩ := standardDiskArc_cover n hn ⟨y.val, hyS⟩
    have hi' : a i s = x := Subtype.ext hi
    have hj' : a j t = y := Subtype.ext hj
    rw [← hi', ← hj'] at he ⊢
    exact standardDiskProjection_boundary_eqvGen Γ C o hInv hc f hcompact hmodel hcenter
      hconv ho hgeo e hF i j s t he
  · exact eqvGenPairedDisk_projection Γ C o hInv hc f hcompact hmodel hcenter hconv ho hgeo e hF


/-- The canonical map from the independently defined paired standard disk to the original Q. -/
def actualPairedDiskMap : PairedDisk n S τ → Space Γ C :=
  Quot.lift (actualStandardDiskProjection Γ C o hInv hc f hcompact hmodel hcenter e hF)
    (fun _ _ h => pairedDiskRelation_projection Γ C o hInv hc f hcompact hmodel hcenter
      hconv ho hgeo e hF h)

lemma actualPairedDiskMap_mk (z : closedBall (0 : ℂ) 1) :
    actualPairedDiskMap Γ C o hInv hc f hcompact hmodel hcenter hconv ho hgeo e hF
      (Quot.mk R z) =
      actualStandardDiskProjection Γ C o hInv hc f hcompact hmodel hcenter e hF z := rfl

lemma actualPairedDiskMap_continuous :
    Continuous (actualPairedDiskMap Γ C o hInv hc f hcompact hmodel hcenter hconv ho hgeo e hF) :=
  continuous_quot_lift _
    (actualStandardDiskProjection_continuous Γ C o hInv hc f hcompact hmodel hcenter e hF)

include hI in
lemma actualPairedDiskMap_injective :
    Function.Injective
      (actualPairedDiskMap Γ C o hInv hc f hcompact hmodel hcenter hconv ho hgeo e hF) := by
  intro u v
  induction u using Quot.ind with
  | _ x =>
    induction v using Quot.ind with
    | _ y =>
      intro he
      apply Quot.eqvGen_sound
      exact (actualStandardDiskProjection_fiber_iff Γ C o hInv hc f hcompact hmodel hcenter
        hconv ho hgeo e hF hI x y).mp he

lemma actualPairedDiskMap_surjective :
    Function.Surjective
      (actualPairedDiskMap Γ C o hInv hc f hcompact hmodel hcenter hconv ho hgeo e hF) := by
  intro q
  obtain ⟨z, hz⟩ := fundamentalProjection_surjective Γ C o hInv q
  let H := affineSideParameterHomeomorph Γ C o hInv hc f hcompact hmodel e hF
  let T := actualStandardDiskHomeomorph Γ C o f hcompact hmodel hcenter e hF
  refine ⟨Quot.mk R (T.symm (H z)), ?_⟩
  change fundamentalProjection Γ C o (H.symm (T (T.symm (H z)))) = q
  rw [T.apply_symm_apply, H.symm_apply_apply]
  exact hz

/-- A finite seam matching/reversal presentation of the same actual compact convex quotient. -/
def actualPairedDiskHomeomorph : PairedDisk n S τ ≃ₜ Space Γ C :=
  (Equiv.ofBijective
    (actualPairedDiskMap Γ C o hInv hc f hcompact hmodel hcenter hconv ho hgeo e hF)
    ⟨actualPairedDiskMap_injective Γ C o hInv hc f hcompact hmodel hcenter hconv ho hgeo e hF hI,
      actualPairedDiskMap_surjective Γ C o hInv hc f hcompact hmodel hcenter
        hconv ho hgeo e hF⟩).toHomeomorphOfContinuousClosed
      (actualPairedDiskMap_continuous Γ C o hInv hc f hcompact hmodel hcenter
        hconv ho hgeo e hF)
      (actualPairedDiskMap_continuous Γ C o hInv hc f hcompact hmodel hcenter
        hconv ho hgeo e hF).isClosedMap

lemma actualPairedDiskHomeomorph_mk (z : closedBall (0 : ℂ) 1) :
    actualPairedDiskHomeomorph Γ C o hInv hc f hcompact hmodel hcenter hconv ho hgeo e hF hI
      (Quot.mk R z) =
      fundamentalProjection Γ C o
        ((affineSideParameterHomeomorph Γ C o hInv hc f hcompact hmodel e hF).symm
          (actualStandardDiskHomeomorph Γ C o f hcompact hmodel hcenter e hF z)) := rfl

lemma actualPairedDiskHomeomorph_vertex (i : Fin n) :
    actualPairedDiskHomeomorph Γ C o hInv hc f hcompact hmodel hcenter hconv ho hgeo e hF hI
      (Quot.mk R (a i 0)) =
      fundamentalProjection Γ C o (orderedFundamentalVertex Γ C o f hmodel hcenter i) :=
  actualStandardDiskProjection_vertex Γ C o hInv hc f hcompact hmodel hcenter e hF i

/-- This retains the original characteristic map associated to this very same e. -/
lemma actualPairedDiskHomeomorph_characteristic (z : closedBall (0 : ℂ) 1) :
    actualPairedDiskHomeomorph Γ C o hInv hc f hcompact hmodel hcenter hconv ho hgeo e hF hI
      (Quot.mk R z) =
    characteristicFromDisk Γ C o e
      ((closedBallExtension (actualStraighteningSphereHomeomorph Γ C o hInv hc f hcompact hmodel
        e hF)).symm (e.symm
          (actualStandardDiskHomeomorph Γ C o f hcompact hmodel hcenter e hF z))).val := by
  have h := affineSideParameter_characteristic Γ C o hInv hc f hcompact hmodel e hF
    (e.symm (actualStandardDiskHomeomorph Γ C o f hcompact hmodel hcenter e hF z))
  rw [actualPairedDiskHomeomorph_mk]
  simpa only [Homeomorph.apply_symm_apply] using h

end WP.Geometry.HyperbolicModel.ConvexDomain
