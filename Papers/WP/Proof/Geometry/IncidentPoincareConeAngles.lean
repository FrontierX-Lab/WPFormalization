import Papers.WP.Proof.Geometry.ActualChartConeTiling
import Papers.WP.Proof.Geometry.ActualVertexAngleSplit
import Mathlib.Topology.Algebra.Module.FiniteDimension

noncomputable section
open scoped UpperHalfPlane MatrixGroups Pointwise Topology
open Set InnerProductGeometry
open WP.Geometry.CircularSectors WP.Geometry.CornerCones WP.Geometry.EuclideanConvexFan
open WP.Geometry.HyperbolicModel

namespace WP.Geometry.HyperbolicGaussBonnet

/-- This is the same actual inverse-Klein differential at the one original finite z. -/
def closedKleinTangentEquiv (z : ℍ) : ℂ ≃L[ℝ] ℂ :=
  (LinearEquiv.ofInjectiveEndo (closedKleinTangentMap z)
    (closedKleinTangentMap_injective z)).toContinuousLinearEquiv

/-- The exact determinant factor is positive; the inverse Klein map is not asserted
Euclidean conformal. Its common positive Poincare scale does not affect these angles. -/
theorem closedKleinTangentMap_cross (z : ℍ) (a b : ℂ) :
    cross (closedKleinTangentMap z a) (closedKleinTangentMap z b) =
      kleinDenom z ^ 3 / (8 * z.im) * cross a b := by
  change (kleinDenom z / 2 * (a.re + z.re * a.im)) *
      (kleinDenom z / (4 * z.im) * ((1 - z.re ^ 2 + z.im ^ 2) * b.im - 2 * z.re * b.re)) -
    (kleinDenom z / (4 * z.im) * ((1 - z.re ^ 2 + z.im ^ 2) * a.im - 2 * z.re * a.re)) *
      (kleinDenom z / 2 * (b.re + z.re * b.im)) = _
  dsimp only [cross]
  field_simp [z.im_pos.ne']
  dsimp only [kleinDenom]
  ring

theorem closedKleinTangentMap_cross_pos (z : ℍ) (a b : ℂ) (hab : 0 < cross a b) :
    0 < cross (closedKleinTangentMap z a) (closedKleinTangentMap z b) := by
  rw [closedKleinTangentMap_cross]
  exact mul_pos (div_pos (pow_pos (kleinDenom_pos z) 3) (mul_pos (by norm_num) z.im_pos)) hab

end WP.Geometry.HyperbolicGaussBonnet

namespace WP.Geometry.ConeAnglePartitions

/-- One real-linear homeomorphism transports every actual cone with the same map. -/
theorem linearEquiv_image_positiveCone (e : ℂ ≃L[ℝ] ℂ) (a b : ℂ) :
    e '' positiveCone a b = positiveCone (e a) (e b) := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact (mem_positiveCone_linear_iff e.toContinuousLinearMap e.injective a b y).mpr hy
  · intro hx
    refine ⟨e.symm x, ?_, e.apply_symm_apply x⟩
    exact (mem_positiveCone_linear_iff e.toContinuousLinearMap e.injective a b (e.symm x)).mp
      (by change e (e.symm x) ∈ positiveCone (e a) (e b); simpa only [e.apply_symm_apply] using hx)

theorem linearEquiv_cones_cover {ι : Type*} (e : ℂ ≃L[ℝ] ℂ) (a b : ι → ℂ)
    (hc : (⋃ i, positiveCone (a i) (b i)) = univ) :
    (⋃ i, positiveCone (e (a i)) (e (b i))) = univ := by
  ext x
  constructor
  · intro _
    trivial
  · intro _
    have hy : e.symm x ∈ ⋃ i, positiveCone (a i) (b i) := by rw [hc]; trivial
    obtain ⟨i, hi⟩ := mem_iUnion.mp hy
    apply mem_iUnion.mpr
    refine ⟨i, ?_⟩
    rw [← linearEquiv_image_positiveCone]
    exact ⟨e.symm x, hi, e.apply_symm_apply x⟩

theorem linearEquiv_cones_interiors_disjoint {ι : Type*} (e : ℂ ≃L[ℝ] ℂ) (a b : ι → ℂ)
    (hd : Pairwise (fun i j => Disjoint (interior (positiveCone (a i) (b i)))
      (interior (positiveCone (a j) (b j))))) :
    Pairwise (fun i j => Disjoint (interior (positiveCone (e (a i)) (e (b i))))
      (interior (positiveCone (e (a j)) (e (b j))))) := by
  intro i j hij
  rw [← linearEquiv_image_positiveCone, ← linearEquiv_image_positiveCone]
  change Disjoint (interior (e.toHomeomorph '' positiveCone (a i) (b i)))
    (interior (e.toHomeomorph '' positiveCone (a j) (b j)))
  rw [← e.toHomeomorph.image_interior, ← e.toHomeomorph.image_interior]
  apply Set.disjoint_left.mpr
  rintro x ⟨u, hu, he⟩ ⟨v, hv, he'⟩
  have huv : u = v := e.injective (he.trans he'.symm)
  exact Set.disjoint_left.mp (hd hij) hu (huv ▸ hv)

end WP.Geometry.ConeAnglePartitions

namespace WP.Geometry.HyperbolicDirichlet
open WP.Geometry.HyperbolicGaussBonnet

/-- The genuine forward/previous pair is next then previous, the strictly positive
orientation. Both are the actual gamma-images in the common K(z) chart. -/
def incidentChartRays (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (hf : OrbitSurface.area Γ univ ≠ ⊤) (o : ℍ) (F : Finset Γ)
    (hD : dirichletCell Γ o = finiteDirichletRegion Γ o F) (z : ℍ)
    (hz : z ∈ dirichletCell Γ o) (hv : klein z ∈ dirichletVertices Γ o F)
    (γ : incidentTiles Γ o z) : ℂ × ℂ :=
  let j := incidentVertexIndex Γ hf o F hD z hz hv γ
  let p := orderedDirichletVertex Γ o F hD
  let g := Matrix.SpecialLinearGroup.mapGL ℝ ((γ : Γ) : SL(2, ℝ))
  (kleinAction g (p (finRotate (dirichletVertices Γ o F).card j)) - klein z,
    kleinAction g (p ((finRotate (dirichletVertices Γ o F).card).symm j)) - klein z)

theorem incidentChartCone_eq_positive_rays (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
    [IsCancelSMul Γ ℍ] (hf : OrbitSurface.area Γ univ ≠ ⊤) (o : ℍ) (F : Finset Γ)
    (hD : dirichletCell Γ o = finiteDirichletRegion Γ o F) (z : ℍ)
    (hz : z ∈ dirichletCell Γ o) (hv : klein z ∈ dirichletVertices Γ o F)
    (γ : incidentTiles Γ o z) :
    incidentChartCone Γ hf o F hD z hz hv γ =
      positiveCone (incidentChartRays Γ hf o F hD z hz hv γ).1
        (incidentChartRays Γ hf o F hD z hz hv γ).2 := positiveCone_comm _ _

theorem incidentChartRays_cross_pos (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
    [IsCancelSMul Γ ℍ] (hf : OrbitSurface.area Γ univ ≠ ⊤) (o : ℍ) (F : Finset Γ)
    (hD : dirichletCell Γ o = finiteDirichletRegion Γ o F) (z : ℍ)
    (hz : z ∈ dirichletCell Γ o) (hv : klein z ∈ dirichletVertices Γ o F)
    (γ : incidentTiles Γ o z) :
    0 < cross (incidentChartRays Γ hf o F hD z hz hv γ).1
      (incidentChartRays Γ hf o F hD z hz hv γ).2 := by
  let j := incidentVertexIndex Γ hf o F hD z hz hv γ
  let p := orderedDirichletVertex Γ o F hD
  let g := Matrix.SpecialLinearGroup.mapGL ℝ ((γ : Γ) : SL(2, ℝ))
  have hn (k : Fin (dirichletVertices Γ o F).card) : ‖p k‖ ≤ 1 :=
    dirichletVertices_norm_le_one Γ hf o F hD _ (dirichletVertexEnumeration Γ o F hD k).2
  have hvertex : klein ((γ : Γ)⁻¹ • z) = p j :=
    incidentVertexIndex_spec Γ hf o F hD z hz hv γ
  have hbase : kleinAction g (p j) = klein z := by
    rw [← hvertex, kleinAction_klein]
    change klein ((γ : Γ) • ((γ : Γ)⁻¹ • z)) = klein z
    rw [smul_inv_smul]
  have hdet : g.val.det = 1 := by simp [g]
  have h := (kleinAction_orient_sign_closed g (p j)
    (p (finRotate (dirichletVertices Γ o F).card j))
    (p ((finRotate (dirichletVertices Γ o F).card).symm j)) (hn j) (hn _) (hn _)).1.mpr
      (by simpa only [hdet, one_pow, one_mul, orient, p] using
        actual_corner_cross_pos Γ hf o F hD j)
  rw [hbase] at h
  exact h

/-- The angle after the one common original inverse differential is exactly the original
inverse tile vertex's own Poincare angle, by the proved genuine SL derivative invariance. -/
theorem incident_poincare_angle_eq_vertex (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
    [IsCancelSMul Γ ℍ] (hf : OrbitSurface.area Γ univ ≠ ⊤) (o : ℍ) (F : Finset Γ)
    (hD : dirichletCell Γ o = finiteDirichletRegion Γ o F) (z : ℍ)
    (hz : z ∈ dirichletCell Γ o) (hv : klein z ∈ dirichletVertices Γ o F)
    (γ : incidentTiles Γ o z) :
    angle (closedKleinTangentMap z (incidentChartRays Γ hf o F hD z hz hv γ).1)
      (closedKleinTangentMap z (incidentChartRays Γ hf o F hD z hz hv γ).2) =
      actualDirichletVertexAngle Γ o F hD (incidentVertexIndex Γ hf o F hD z hz hv γ) := by
  let j := incidentVertexIndex Γ hf o F hD z hz hv γ
  let p := orderedDirichletVertex Γ o F hD
  let q : ℍ := (γ : Γ)⁻¹ • z
  let S : SL(2, ℝ) := (γ : Γ)
  have hj : klein q = p j := incidentVertexIndex_spec Γ hf o F hD z hz hv γ
  have hSq : S • q = z := smul_inv_smul (γ : Γ) z
  have hn (k : Fin (dirichletVertices Γ o F).card) : ‖p k‖ ≤ 1 :=
    dirichletVertices_norm_le_one Γ hf o F hD _ (dirichletVertexEnumeration Γ o F hD k).2
  have he := canonicalKleinAngle_smul S q
    (p (finRotate (dirichletVertices Γ o F).card j))
    (p ((finRotate (dirichletVertices Γ o F).card).symm j)) (hn _) (hn _)
  rw [hSq] at he
  unfold incidentChartRays actualDirichletVertexAngle
  change angle (closedKleinTangentMap z _) (closedKleinTangentMap z _) =
    closedDiskVertexAngle (p j) _ _
  rw [← canonicalKleinAngle_eq, he, ← hj, closedDiskVertexAngle_klein]
  exact canonicalKleinAngle_swap q _ _

end WP.Geometry.HyperbolicDirichlet
