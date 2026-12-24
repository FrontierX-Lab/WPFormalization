import Papers.WP.Proof.Geometry.ConvexKleinEscape
import Papers.WP.Proof.Geometry.ActualFiniteDirichlet
import Papers.WP.Proof.Geometry.DirichletArea

noncomputable section
open scoped UpperHalfPlane MatrixGroups Pointwise Topology
open Set Metric MeasureTheory
open WP.Geometry.HyperbolicGaussBonnet WP.Geometry.HyperbolicModel

namespace WP.Geometry.HyperbolicDirichlet

/-- The whole affine halfspace intersection in the Euclidean complex plane,
without intersecting it with the Klein disk by definition. -/
def fullKleinPolyhedron (Γ : Subgroup SL(2, ℝ)) (o : ℍ) (F : Finset Γ) : Set ℂ :=
  {w | ∀ a ∈ F, kleinDistanceForm o (a • o) w ≤ 0}

theorem isClosed_fullKleinPolyhedron (Γ : Subgroup SL(2, ℝ)) (o : ℍ) (F : Finset Γ) :
    IsClosed (fullKleinPolyhedron Γ o F) := by
  have he : fullKleinPolyhedron Γ o F =
      ⋂ a : F, {w : ℂ | kleinDistanceForm o ((a : Γ) • o) w ≤ 0} := by
    ext w
    simp only [fullKleinPolyhedron, mem_ofPred_eq, mem_iInter, Subtype.forall]
  rw [he]
  apply isClosed_iInter
  intro a
  apply isClosed_le ?_ continuous_const
  unfold kleinDistanceForm
  fun_prop

theorem convex_fullKleinPolyhedron (Γ : Subgroup SL(2, ℝ)) (o : ℍ) (F : Finset Γ) :
    Convex ℝ (fullKleinPolyhedron Γ o F) := by
  intro v hv w hw a b ha hb hab γ hγ
  exact convex_klein_halfplane o (γ • o) (hv γ hγ) (hw γ hγ) ha hb hab

theorem klein_image_cell_full (Γ : Subgroup SL(2, ℝ)) (o : ℍ) (F : Finset Γ)
    (hD : dirichletCell Γ o = finiteDirichletRegion Γ o F) :
    klein '' dirichletCell Γ o = Metric.ball 0 1 ∩ fullKleinPolyhedron Γ o F := by
  rw [hD]
  exact klein_image_finiteRegion Γ o F

theorem klein_center_interior_full (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
    [IsCancelSMul Γ ℍ] (o : ℍ) (F : Finset Γ)
    (hD : dirichletCell Γ o = finiteDirichletRegion Γ o F) :
    klein o ∈ interior (fullKleinPolyhedron Γ o F) := by
  have hmap : IsOpenMap klein := by
    change IsOpenMap ((Subtype.val : Metric.ball (0 : ℂ) 1 → ℂ) ∘ kleinHomeomorph)
    exact isOpen_ball.isOpenMap_subtype_val.comp kleinHomeomorph.isOpenMap
  have hsub : klein '' interior (dirichletCell Γ o) ⊆ fullKleinPolyhedron Γ o F := by
    rintro w ⟨z, hz, rfl⟩
    have hzF : z ∈ finiteDirichletRegion Γ o F := by rw [← hD]; exact interior_subset hz
    exact fun a ha => (dist_le_iff_klein_halfplane o (a • o) z).mp (hzF a ha)
  have ho : o ∈ interior (dirichletCell Γ o) :=
    explicit_ball_subset_interior Γ o (mem_ball_self (dirichletRadius_pos Γ o))
  exact interior_maximal hsub (hmap _ isOpen_interior) ⟨o, ho, rfl⟩

/-- Finite area excludes outside points of the whole affine intersection.
This does not follow merely from boundedness of the already disk-cut image. -/
theorem fullKleinPolyhedron_subset_disk (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
    [IsCancelSMul Γ ℍ] (hf : OrbitSurface.area Γ univ ≠ ⊤) (o : ℍ) (F : Finset Γ)
    (hD : dirichletCell Γ o = finiteDirichletRegion Γ o F) :
    fullKleinPolyhedron Γ o F ⊆ closedBall (0 : ℂ) 1 := by
  apply convex_finite_poincare_preimage_subset_closedBall _ (convex_fullKleinPolyhedron Γ o F)
    (klein o) (klein_center_interior_full Γ o F hD) (klein_norm_lt_one o) (dirichletCell Γ o)
  · rw [← area_univ_eq_volume_dirichletCell Γ o]
    exact hf
  · intro z hz
    rw [extendedKlein_coe] at hz
    rw [hD]
    exact fun a ha => (dist_le_iff_klein_halfplane o (a • o) z).mpr (hz a ha)

theorem isCompact_fullKleinPolyhedron (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
    [IsCancelSMul Γ ℍ] (hf : OrbitSurface.area Γ univ ≠ ⊤) (o : ℍ) (F : Finset Γ)
    (hD : dirichletCell Γ o = finiteDirichletRegion Γ o F) :
    IsCompact (fullKleinPolyhedron Γ o F) :=
  (isCompact_closedBall (0 : ℂ) 1).of_isClosed_subset (isClosed_fullKleinPolyhedron Γ o F)
    (fullKleinPolyhedron_subset_disk Γ hf o F hD)

end WP.Geometry.HyperbolicDirichlet
