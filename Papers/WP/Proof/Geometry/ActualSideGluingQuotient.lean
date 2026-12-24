import Papers.WP.Proof.Geometry.ActualSideGluingFiber
import Mathlib.Topology.LocallyFinite
import Mathlib.Topology.ContinuousMap.Basic
import Mathlib.Topology.Homeomorph.Quotient

noncomputable section
open scoped UpperHalfPlane MatrixGroups Pointwise Topology
open Set Metric Relation _root_.Topology
open WP.Geometry.HyperbolicGaussBonnet WP.Geometry.HyperbolicModel

namespace WP.Geometry.HyperbolicDirichlet

/-- The actual closed Dirichlet tiles form a locally finite family in the original ℍ. -/
theorem locallyFinite_dirichletTiles (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] (o : ℍ) :
    LocallyFinite (dirichletTile Γ o) := by
  intro z
  obtain ⟨ε, hε, htiles⟩ := exists_incident_tile_radius Γ o z
  refine ⟨ball z ε, ball_mem_nhds z hε, (incidentTiles Γ o z).finite_toSet.subset ?_⟩
  intro γ hγ
  change (dirichletTile Γ o γ ∩ ball z ε).Nonempty at hγ
  exact (htiles γ).mp (by simpa only [inter_comm] using hγ)

/-- Every closed subset of the genuine closed cell has closed Γ-saturation upstairs. -/
theorem isClosed_actual_cell_saturation (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
    (o : ℍ) (A : Set ℍ) (hA : A ⊆ dirichletCell Γ o) (hc : IsClosed A) :
    IsClosed (⋃ γ : Γ, γ • A) := by
  have hlf : LocallyFinite (fun γ : Γ => γ • A) :=
    (locallyFinite_dirichletTiles Γ o).subset (fun _ => smul_set_mono hA)
  apply hlf.isClosed_iUnion
  intro γ
  have hm : IsClosedMap (fun z : ℍ => γ • z) :=
    IsClosedMap.of_inverse (OrbitSurface.isometry_action Γ γ⁻¹).continuous
      (fun z => smul_inv_smul γ z) (fun z => inv_smul_smul γ z)
  exact hm A hc

/-- Exact saturation, for the original orbit projection rather than a model carrier. -/
theorem actual_projection_preimage_image (Γ : Subgroup SL(2, ℝ)) (A : Set ℍ) :
    OrbitSurface.projection Γ ⁻¹' (OrbitSurface.projection Γ '' A) = ⋃ γ : Γ, γ • A := by
  ext z
  constructor
  · rintro ⟨w, hw, he⟩
    obtain ⟨γ, hγ⟩ := (OrbitSurface.projection_eq_iff Γ w z).mp he
    exact mem_iUnion.mpr ⟨γ, hγ ▸ smul_mem_smul_set hw⟩
  · intro hz
    obtain ⟨γ, w, hw, he⟩ := mem_iUnion.mp hz
    exact ⟨w, hw, by rw [← he, OrbitSurface.projection_smul]⟩

/-- The projection of the original closed Dirichlet fundamental region is a closed map.
This uses locally finite translates, not compactness or a continuous-bijection argument. -/
theorem isClosedMap_dirichlet_projection (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
    (o : ℍ) : IsClosedMap (fun z : dirichletCell Γ o => OrbitSurface.projection Γ z) := by
  intro A hA
  let A₀ : Set ℍ := Subtype.val '' A
  have hc : IsClosed A₀ := (isClosed_dirichletCell Γ o).isClosedMap_subtype_val A hA
  have hsub : A₀ ⊆ dirichletCell Γ o := by
    rintro _ ⟨z, _, rfl⟩
    exact z.property
  have hq := (OrbitSurface.isOpenQuotientMap_projection Γ).isQuotientMap
  apply ((isQuotientMap_iff_isClosed.mp hq).2 _).mpr
  have he : (fun z : dirichletCell Γ o => OrbitSurface.projection Γ z) '' A =
      OrbitSurface.projection Γ '' A₀ := by exact (image_image _ _ _).symm
  rw [he, actual_projection_preimage_image]
  exact isClosed_actual_cell_saturation Γ o A₀ hsub hc

/-- The actual closed fundamental-region projection is a genuine quotient map. -/
theorem isQuotientMap_dirichlet_projection (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
    (o : ℍ) : IsQuotientMap (fun z : dirichletCell Γ o => OrbitSurface.projection Γ z) := by
  apply (isClosedMap_dirichlet_projection Γ o).isQuotientMap
    ((OrbitSurface.continuous_projection Γ).comp continuous_subtype_val)
  intro x
  obtain ⟨z, hz, he⟩ := projection_dirichletCell_surjective Γ o x
  exact ⟨⟨z, hz⟩, he⟩

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (hf : OrbitSurface.area Γ univ ≠ ⊤) (o : ℍ) (F : Finset Γ)
    (hD : dirichletCell Γ o = finiteDirichletRegion Γ o F)

omit [IsCancelSMul Γ ℍ] in
/-- The original quotient projection remains a quotient map in its actual Klein cell. -/
theorem isQuotientMap_actualKleinProjection :
    IsQuotientMap (actualKleinProjection Γ o F hD) :=
  (isQuotientMap_dirichlet_projection Γ o).comp
    (actualKleinCellHomeomorph Γ o F hD).symm.isQuotientMap

/-- The genuine partial-side-map equivalence on PF ∩ openDisk. -/
def actualSideGluingSetoid : Setoid (actualKleinCell Γ o F) :=
  EqvGen.setoid (actualSideStep Γ o F hD hf)

/-- The actual edge-gluing quotient of the original Dirichlet cell is homeomorphic to
its original orbit surface. No fiber/quotient-map property is an extra premise. -/
def actualSideGluingHomeomorph :
    Quotient (actualSideGluingSetoid Γ hf o F hD) ≃ₜ OrbitSurface Γ :=
  (Homeomorph.Quotient.congrRight
    (r := actualSideGluingSetoid Γ hf o F hD)
    (r' := Setoid.ker (actualKleinProjection Γ o F hD)) (fun w w' =>
    actual_sideEqv_iff_projection Γ hf o F hD w w')).trans
      (Topology.IsQuotientMap.homeomorph
        (f := ⟨actualKleinProjection Γ o F hD,
          (isQuotientMap_actualKleinProjection Γ o F hD).continuous⟩)
        (isQuotientMap_actualKleinProjection Γ o F hD))

/-- This actual homeomorphism descends the original q ∘ K⁻¹ on every representative. -/
theorem actualSideGluingHomeomorph_mk (w : actualKleinCell Γ o F) :
    actualSideGluingHomeomorph Γ hf o F hD
      (Quotient.mk (actualSideGluingSetoid Γ hf o F hD) w) =
        actualKleinProjection Γ o F hD w := rfl

/-- The original finite-area discrete/free Γ supplies all geometric data for the
actual side-gluing homeomorphism; no polygon or carrier is postulated. -/
theorem exists_actual_side_gluing_homeomorph :
    ∃ (o : ℍ) (F : Finset Γ) (hD : dirichletCell Γ o = finiteDirichletRegion Γ o F),
      Nonempty (Quotient (actualSideGluingSetoid Γ hf o F hD) ≃ₜ OrbitSurface Γ) := by
  obtain ⟨o, _, F, hD, _⟩ := exists_actual_global_klein_polygon Γ hf
  exact ⟨o, F, hD, ⟨actualSideGluingHomeomorph Γ hf o F hD⟩⟩

end WP.Geometry.HyperbolicDirichlet
