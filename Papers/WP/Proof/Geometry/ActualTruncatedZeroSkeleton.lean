import Papers.WP.Proof.Geometry.ActualCutPointFibers
import Papers.WP.Proof.Geometry.ActualIncidentCyclicNeighbors

noncomputable section
open scoped UpperHalfPlane MatrixGroups Pointwise Topology
open Set Metric Topology unitInterval
open WP.Geometry.HyperbolicGaussBonnet WP.Geometry.HyperbolicModel
open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicMargulis WP.Geometry.RetainedSides
open WP.Geometry.HyperbolicModel.Axial.AxisClassification

namespace WP.Geometry.HyperbolicDirichlet

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
variable (o : ℍ) (F : Finset Γ) (hD : dirichletCell Γ o = finiteDirichletRegion Γ o F)
variable (P : ActualIdealIndex Γ o F hD → SL(2, ℝ)) (q : ActualIdealIndex Γ o F hD → ℝ)
variable (δ : ℝ) (hq : ∀ i, q i ≠ 0) (hδ : 0 < δ) (hf : OrbitSurface.area Γ univ ≠ ⊤)
variable (hpole : ∀ i : ActualIdealIndex Γ o F hD, orderedDirichletVertex Γ o F hD i =
  kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ (P i)) Complex.I)
variable (hhigh : ∀ i : ActualIdealIndex Γ o F hD,
  actualIdealStripThreshold Γ hf o F hD i (P i) (hpole i) < actualHorocycleHeight (q i) δ)
variable (havoid : ∀ i : ActualIdealIndex Γ o F hD,
  Disjoint (actualClosedCuspCap (P i) (actualHorocycleHeight (q i) δ))
    (actualIdealForbidden Γ o F hD i))
variable (hdisj : Pairwise (fun i k : ActualIdealIndex Γ o F hD => Disjoint
  (actualClosedCuspCap (P i) (actualHorocycleHeight (q i) δ))
  (actualClosedCuspCap (P k) (actualHorocycleHeight (q k) δ))))
variable (hcut : actualTruncatedCell Γ o δ = dirichletCell Γ o \
  ⋃ i : ActualIdealIndex Γ o F hD,
    {z : ℍ | actualHorocycleHeight (q i) δ < ((P i)⁻¹ • z).im})


/-- Finite original vertices of the original complete cyclic enumeration. -/
abbrev ActualFiniteCornerIndex :=
  {j : Fin (dirichletVertices Γ o F).card // ‖orderedDirichletVertex Γ o F hD j‖ < 1}

/-- The true ORIGINAL H2 point of each finite original vertex, independent of cusp frames. -/
def actualFiniteCornerPoint (i : ActualFiniteCornerIndex Γ o F hD) : ℍ :=
  kleinHomeomorph.symm ⟨orderedDirichletVertex Γ o F hD i, by simpa using i.property⟩

@[simp] theorem klein_actualFiniteCornerPoint (i : ActualFiniteCornerIndex Γ o F hD) :
    klein (actualFiniteCornerPoint Γ o F hD i) = orderedDirichletVertex Γ o F hD i :=
  congrArg Subtype.val (kleinHomeomorph.apply_symm_apply _)

/-- Finite corners are exactly the existing retained native start, at ANY actual δ. -/
theorem actualFiniteCornerPoint_eq_start (i : ActualFiniteCornerIndex Γ o F hD) :
    actualFiniteCornerPoint Γ o F hD i = retainedSideStartPoint Γ o F hD P q δ hq hδ hf i := by
  apply klein_injective
  rw [klein_actualFiniteCornerPoint, klein_retainedSideStartPoint]
  simp only [retainedSideStart, dite_eq_right i.property.ne]

include hq hδ hf hpole hhigh havoid hdisj hcut in
/-- True finite original vertices lie in the SAME actual D and intrinsic small core. -/
theorem actualFiniteCornerPoint_mem_cell_and_core (i : ActualFiniteCornerIndex Γ o F hD) :
    actualFiniteCornerPoint Γ o F hD i ∈ dirichletCell Γ o ∧
      OrbitSurface.projection Γ (actualFiniteCornerPoint Γ o F hD i) ∈
        deepParabolicTruncation Γ δ := by
  have hh := (retainedSideStartPoint_mem Γ o F hD P q δ hq hδ hf
    hpole hhigh havoid hdisj hcut i).2
  rw [← actualFiniteCornerPoint_eq_start Γ o F hD P q δ hq hδ hf i] at hh
  exact hh

/-- Actual finite original Γ-vertex classes, as the genuine finite image in the
ORIGINAL orbit surface. No artificial quotient or desired count is a data field. -/
def actualProjectedFiniteCorners : Finset (OrbitSurface Γ) := by
  classical
  exact Finset.univ.image (fun i : ActualFiniteCornerIndex Γ o F hD =>
    OrbitSurface.projection Γ (actualFiniteCornerPoint Γ o F hD i))

/-- Vf is the actual number of finite Γ-vertex classes, via the original projection.
No claim identifying this number with genus/Euler or an unproved cell count is made. -/
def actualFiniteCornerClassCount : ℕ := (actualProjectedFiniteCorners Γ o F hD).card

/-- The finite-corner relation is EXACTLY the genuine original Γ orbit relation. -/
theorem actualFiniteCorner_projection_eq_iff (i j : ActualFiniteCornerIndex Γ o F hD) :
    OrbitSurface.projection Γ (actualFiniteCornerPoint Γ o F hD i) =
      OrbitSurface.projection Γ (actualFiniteCornerPoint Γ o F hD j) ↔
      ∃ a : Γ, a • actualFiniteCornerPoint Γ o F hD i = actualFiniteCornerPoint Γ o F hD j :=
  OrbitSurface.projection_eq_iff Γ _ _

/-- This is the actual finite quotient image, equipped with its actual ambient values. -/
def actualTruncatedZeroSkeleton : Finset (OrbitSurface Γ) := by
  classical
  exact actualProjectedFiniteCorners Γ o F hD ∪
    actualProjectedCutPoints Γ o F hD P q δ hq hδ hf

include hf hpole hhigh havoid hdisj hcut in
/-- No actual original finite Γ-vertex class is an actual cutpoint class. -/
theorem projectedFiniteCorners_disjoint_cutPoints :
    Disjoint (actualProjectedFiniteCorners Γ o F hD)
      (actualProjectedCutPoints Γ o F hD P q δ hq hδ hf) := by
  classical
  apply Finset.disjoint_left.mpr
  intro x hxv hxc
  obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hxv
  obtain ⟨a, _, ha⟩ := Finset.mem_image.mp hxc
  have hvD := (actualFiniteCornerPoint_mem_cell_and_core Γ o F hD P q δ hq hδ hf
    hpole hhigh havoid hdisj hcut i).1
  have hv : klein (actualFiniteCornerPoint Γ o F hD i) ∈ dirichletVertices Γ o F := by
    rw [klein_actualFiniteCornerPoint]
    exact (dirichletVertexEnumeration Γ o F hD i).2
  have he : OrbitSurface.projection Γ (actualFiniteCornerPoint Γ o F hD i) =
      OrbitSurface.projection Γ (actualTruncationCutPoint Γ o F hD P q δ hq hδ hf a) :=
    hi.trans ha.symm
  rcases a with ⟨j, b⟩
  cases b
  · have hopen := actualCutPoint_right_open_edge Γ o F hD P q δ hq hδ hf hpole hhigh havoid j
    apply finite_vertex_projection_ne_open_side Γ hf o F hD _ hvD hv
      ((finRotate (dirichletVertices Γ o F).card).symm j) _ ?_ he
    simpa only [Equiv.apply_symm_apply] using hopen
  · exact finite_vertex_projection_ne_open_side Γ hf o F hD _ hvD hv j _
      (actualCutPoint_left_open_edge Γ o F hD P q δ hq hδ hf hpole hhigh havoid j) he

include hf hpole hhigh havoid hdisj hcut in
/-- Every actual 0-skeleton value lies in the SAME original intrinsic δ core. -/
theorem actualTruncatedZeroSkeleton_subset_core :
    (actualTruncatedZeroSkeleton Γ o F hD P q δ hq hδ hf : Set (OrbitSurface Γ)) ⊆
      deepParabolicTruncation Γ δ := by
  classical
  intro x hx
  rcases Finset.mem_union.mp hx with hv | hc
  · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv
    exact (actualFiniteCornerPoint_mem_cell_and_core Γ o F hD P q δ hq hδ hf
      hpole hhigh havoid hdisj hcut i).2
  · obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hc
    exact (actualCutPoint_mem_cell_and_core Γ o F hD P q δ hq hδ hf
      hpole hhigh havoid hdisj hcut a).2

include hf hpole hhigh havoid hdisj hcut in
/-- The genuine finite projected 0-skeleton has Vf+Ni values, from actual disjointness
and the proved true cut-fiber bijection; neither cardinal is supplied as a structure field. -/
theorem card_actualTruncatedZeroSkeleton :
    (actualTruncatedZeroSkeleton Γ o F hD P q δ hq hδ hf).card =
      actualFiniteCornerClassCount Γ o F hD + Fintype.card (ActualIdealIndex Γ o F hD) := by
  classical
  rw [actualTruncatedZeroSkeleton, Finset.card_union_of_disjoint
    (projectedFiniteCorners_disjoint_cutPoints Γ o F hD P q δ hq hδ hf
      hpole hhigh havoid hdisj hcut),
    card_actualProjectedCutPoints Γ o F hD P q δ hq hδ hf hpole hhigh havoid hdisj hcut]
  rfl


include hf in
/-- Actual original finite corners lie in D independently of ANY cusp frames or depth. -/
theorem actualFiniteCornerPoint_mem_cell (i : ActualFiniteCornerIndex Γ o F hD) :
    actualFiniteCornerPoint Γ o F hD i ∈ dirichletCell Γ o := by
  apply mem_dirichletCell_of_cyclicSide Γ hf o F hD i
  rw [klein_actualFiniteCornerPoint]
  exact left_mem_segment ℝ _ _

include hf in
/-- Existing sole-accepted original finite orbit/cycle geometry identifies finite-corner
projection fibers with the ACTUAL ν-cycles, on the same finite original vertices. -/
theorem actualFiniteCorner_projection_iff_cycle (i j : ActualFiniteCornerIndex Γ o F hD) :
    OrbitSurface.projection Γ (actualFiniteCornerPoint Γ o F hD i) =
      OrbitSurface.projection Γ (actualFiniteCornerPoint Γ o F hD j) ↔
      (actualVertexCycle Γ hf o F hD).SameCycle i.val j.val := by
  let z := actualFiniteCornerPoint Γ o F hD i
  have hzD : z ∈ dirichletCell Γ o := actualFiniteCornerPoint_mem_cell Γ o F hD hf i
  have hv : klein z ∈ dirichletVertices Γ o F := by
    rw [klein_actualFiniteCornerPoint]
    exact (dirichletVertexEnumeration Γ o F hD i).2
  let oneIncident : incidentTiles Γ o z := ⟨1, by
    rw [mem_incidentTiles, dirichletTile, one_smul]
    exact hzD⟩
  have hidx : incidentVertexIndex Γ hf o F hD z hzD hv oneIncident = i.val := by
    apply orderedDirichletVertex_injective Γ o F hD
    have hh := incidentVertexIndex_spec Γ hf o F hD z hzD hv oneIncident
    change klein ((1 : Γ)⁻¹ • z) = _ at hh
    simp only [inv_one, one_smul] at hh
    exact hh.symm.trans (klein_actualFiniteCornerPoint Γ o F hD i)
  have hΓ : OrbitSurface.projection Γ z =
      OrbitSurface.projection Γ (actualFiniteCornerPoint Γ o F hD j) ↔
      j.val ∈ vertexOrbitIndices Γ o F hD z := by
    rw [OrbitSurface.projection_eq_iff, mem_vertexOrbitIndices]
    constructor
    · rintro ⟨a, ha⟩
      exact ⟨a, (congrArg klein ha).trans (klein_actualFiniteCornerPoint Γ o F hD j)⟩
    · rintro ⟨a, ha⟩
      exact ⟨a, klein_injective (ha.trans (klein_actualFiniteCornerPoint Γ o F hD j).symm)⟩
  rw [hΓ, actual_vertex_orbit_iff_same_cycle Γ hf o F hD z hzD hv oneIncident j.val, hidx]

/-- Genuine ν-cycle equivalence restricted to the ACTUAL original finite-vertex indices. -/
def actualFiniteCornerCycleSetoid : Setoid (ActualFiniteCornerIndex Γ o F hD) :=
  Setoid.comap Subtype.val (Equiv.Perm.SameCycle.setoid (actualVertexCycle Γ hf o F hD))

include hf in
/-- Actual finite ν-classes biject to their ORIGINAL quotient projection values. -/
def actualFiniteCornerCycleEquivProjection :
    Quotient (actualFiniteCornerCycleSetoid Γ o F hD hf) ≃
      actualProjectedFiniteCorners Γ o F hD := by
  classical
  let f := fun i : ActualFiniteCornerIndex Γ o F hD =>
    OrbitSurface.projection Γ (actualFiniteCornerPoint Γ o F hD i)
  have hrel (i j : ActualFiniteCornerIndex Γ o F hD) :
      (actualFiniteCornerCycleSetoid Γ o F hD hf).r i j ↔ (Setoid.ker f).r i j :=
    (actualFiniteCorner_projection_iff_cycle Γ o F hD hf i j).symm
  have hr : range f = (actualProjectedFiniteCorners Γ o F hD : Set (OrbitSurface Γ)) := by
    ext x
    simp only [actualProjectedFiniteCorners, Finset.mem_coe, Finset.mem_image, Finset.mem_univ,
      true_and, mem_range, f]
  exact ((Quotient.congrRight hrel).trans (Setoid.quotientKerEquivRange f)).trans (Set.equivOfEq hr)

include hf in
/-- Vf is precisely the number of the ACTUAL finite ν-classes, not a newly supplied count. -/
theorem actualFiniteCornerClassCount_eq_cycles : actualFiniteCornerClassCount Γ o F hD =
    Nat.card (Quotient (actualFiniteCornerCycleSetoid Γ o F hD hf)) := by
  classical
  have he := Nat.card_congr (actualFiniteCornerCycleEquivProjection Γ o F hD hf)
  have hc : Nat.card (actualProjectedFiniteCorners Γ o F hD) =
      (actualProjectedFiniteCorners Γ o F hD).card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_coe]
  exact (he.trans hc).symm

include hq hδ hf hpole hhigh havoid hdisj hcut in
/-- Exact actual 0-skeleton cardinal Vf+Ni, where Vf is the cardinal of the proved
finite original ν-cycle quotient and Ni the number of original ideal vertices. -/
theorem card_actualTruncatedZeroSkeleton_cycles :
    (actualTruncatedZeroSkeleton Γ o F hD P q δ hq hδ hf).card =
      Nat.card (Quotient (actualFiniteCornerCycleSetoid Γ o F hD hf)) +
        Fintype.card (ActualIdealIndex Γ o F hD) := by
  rw [card_actualTruncatedZeroSkeleton Γ o F hD P q δ hq hδ hf
    hpole hhigh havoid hdisj hcut, actualFiniteCornerClassCount_eq_cycles Γ o F hD hf]

end WP.Geometry.HyperbolicDirichlet

namespace WP.Geometry.HyperbolicDirichlet

/-- ONE joint small-depth choice realizes named endpoint pairing, all actual cut fibers,
and the true finite 0-skeleton in the original core with cardinal Vf+Ni. Every geometric
fact comes from the SAME actual original cut producer; none is a wanted input field. -/
theorem exists_actual_truncated_zero_skeleton (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
    [IsCancelSMul Γ ℍ] (hf : OrbitSurface.area Γ univ ≠ ⊤) (o : ℍ)
    (ho : OrbitSurface.projection Γ o ∈ deepParabolicTruncation Γ (1 / 8)) (F : Finset Γ)
    (hD : dirichletCell Γ o = finiteDirichletRegion Γ o F) (depthBound : ℝ)
    (hBound : 0 < depthBound) :
    ∃ (γ : ActualIdealIndex Γ o F hD → Γ) (P : ActualIdealIndex Γ o F hD → SL(2, ℝ))
      (q : ActualIdealIndex Γ o F hD → ℝ) (δ : ℝ) (hδ : 0 < δ) (hq : ∀ i, q i ≠ 0),
      δ < depthBound ∧ δ < 1 / 8 ∧
      (∀ i : ActualIdealIndex Γ o F hD,
        γ i ∈ finiteMeetingPrimitiveLifts Γ hf o ho ∧
        (inFrame (P i) (γ i) = unipotent (q i) ∨ inFrame (P i) (γ i) = -unipotent (q i))) ∧
      (∀ i : ActualIdealIndex Γ o F hD, orderedDirichletVertex Γ o F hD i =
        kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ (P i)) Complex.I) ∧
      (∀ j : Fin (dirichletVertices Γ o F).card,
        (actualEdgeLabel Γ hf o F hD j)⁻¹ • retainedSideStartPoint Γ o F hD P q δ hq hδ hf j =
          retainedSideFinishPoint Γ o F hD P q δ hq hδ hf (actualEdgePairing Γ hf o F hD j) ∧
        (actualEdgeLabel Γ hf o F hD j)⁻¹ • retainedSideFinishPoint Γ o F hD P q δ hq hδ hf j =
          retainedSideStartPoint Γ o F hD P q δ hq hδ hf (actualEdgePairing Γ hf o F hD j)) ∧
      Function.Injective (actualTruncationCutPoint Γ o F hD P q δ hq hδ hf) ∧
      (∀ a b : ActualIdealIndex Γ o F hD × Bool,
        OrbitSurface.projection Γ (actualTruncationCutPoint Γ o F hD P q δ hq hδ hf a) =
          OrbitSurface.projection Γ (actualTruncationCutPoint Γ o F hD P q δ hq hδ hf b) ↔
          actualCutRepresentative Γ o F hD hf a=actualCutRepresentative Γ o F hD hf b) ∧
      (actualProjectedCutPoints Γ o F hD P q δ hq hδ hf).card =
        Fintype.card (ActualIdealIndex Γ o F hD) ∧
      (actualTruncatedZeroSkeleton Γ o F hD P q δ hq hδ hf : Set (OrbitSurface Γ)) ⊆
        deepParabolicTruncation Γ δ ∧
      (actualTruncatedZeroSkeleton Γ o F hD P q δ hq hδ hf).card =
        Nat.card (Quotient (actualFiniteCornerCycleSetoid Γ o F hD hf)) +
          Fintype.card (ActualIdealIndex Γ o F hD) := by
  obtain ⟨γ, P, q, δ, hδ, hq, hpole, hδB, hδe, hγ, hcut, hhigh, havoid, hdisj, _, _⟩ :=
    exists_actual_retained_side_arcs Γ o F hD hf ho depthBound hBound
  exact ⟨γ, P, q, δ, hδ, hq, hδB, hδe, hγ, hpole,
    actual_retained_named_endpoints_reverse Γ o F hD P q δ hq hδ hf hpole hhigh havoid hdisj hcut,
    actualTruncationCutPoint_injective Γ o F hD P q δ hq hδ hf hpole hdisj,
    actual_cut_projection_eq_iff Γ o F hD P q δ hq hδ hf hpole hhigh havoid hdisj hcut,
    card_actualProjectedCutPoints Γ o F hD P q δ hq hδ hf hpole hhigh havoid hdisj hcut,
    actualTruncatedZeroSkeleton_subset_core Γ o F hD P q δ hq hδ hf hpole hhigh havoid hdisj hcut,
    card_actualTruncatedZeroSkeleton_cycles Γ o F hD P q δ hq hδ hf hpole hhigh havoid hdisj hcut⟩

end WP.Geometry.HyperbolicDirichlet
