import Papers.WP.Proof.Geometry.ActualFiniteCutPointFibers
import Papers.WP.Proof.Geometry.CompactConvexIncidentAngleTotals

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped UpperHalfPlane MatrixGroups Pointwise Topology
open Set Metric

namespace WP.Geometry.HyperbolicModel.ConvexDomain

open WP.Geometry.HyperbolicDirichlet WP.Geometry.HyperbolicGaussBonnet
open WP.Geometry.FiniteHalfspaces WP.Geometry.PlanarFaces WP.Geometry.CircularSectors
open WP.Geometry.EuclideanConvexFan WP.Geometry.CornerCones WP.Geometry.CenterFans

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
variable (C : Set ℍ) (o : ℍ) (hInv : Invariant Γ C)
variable {ι : Type*} [Finite ι] (f : ι → ℂ →ᴬ[ℝ] ℝ)
variable (hcenter : klein o ∈ interior (affineRegion f))
variable (hclosure : closure (klein '' fundamentalDomain Γ C o) = affineRegion f)
variable (hpoint : ∀ x : ℍ, x ∈ fundamentalDomain Γ C o ↔ klein x ∈ affineRegion f)
variable (hsub : affineRegion f ⊆ closedBall (0 : ℂ) 1)

include hInv hclosure hpoint hsub in
/-- Only the given ACTUAL H vertex and its actual incident inverse lift are used. -/
lemma real_incident_inverse_vertex (z : fundamentalDomain Γ C o)
    (hz : klein z ∈ (affineRegion f).extremePoints ℝ) (γ : incidentTiles Γ o z.val) :
    ∃ w : fundamentalDomain Γ C o, w.val = (γ : Γ)⁻¹ • z.val ∧
      klein w ∈ (affineRegion f).extremePoints ℝ := by
  have hwD : (γ : Γ)⁻¹ • z.val ∈ dirichletCell Γ o :=
    mem_smul_set_iff_inv_smul_mem.mp ((mem_incidentTiles Γ o z.val γ).mp γ.property)
  let w : fundamentalDomain Γ C o := ⟨(γ : Γ)⁻¹ • z.val, hwD, hInv _ _ z.property.2⟩
  have he : fundamentalProjection Γ C o z = fundamentalProjection Γ C o w := by
    apply Subtype.ext
    exact (OrbitSurface.projection_smul Γ (γ : Γ)⁻¹ z.val).symm
  exact ⟨w, rfl, (relative_vertex_projection_fiber_invariant Γ C o hInv
    f hclosure hpoint hsub z w he).mp hz⟩

include hInv hclosure hpoint hsub in
lemma exists_unique_real_incident_index (z : fundamentalDomain Γ C o)
    (hz : klein z ∈ (affineRegion f).extremePoints ℝ) (γ : incidentTiles Γ o z.val) :
    ∃! i : Fin (affineVertices f).card,
      klein ((γ : Γ)⁻¹ • z.val) = orderedAffineVertex f (klein o) hcenter i := by
  obtain ⟨w, hw, he⟩ := real_incident_inverse_vertex Γ C o hInv f hclosure hpoint hsub z hz γ
  have hr : klein w ∈ range (orderedAffineVertex f (klein o) hcenter) := by
    rw [orderedAffineVertex_range, coe_affineVertices]
    exact he
  obtain ⟨i, hi⟩ := hr
  refine ⟨i, hw ▸ hi.symm, ?_⟩
  intro j hj
  exact orderedAffineVertex_injective f (klein o) hcenter (hj.symm.trans (hw ▸ hi.symm))

/-- The actual incident index, chosen after genuine real inverse-vertex equality. -/
def realIncidentIndex (z : fundamentalDomain Γ C o)
    (hz : klein z ∈ (affineRegion f).extremePoints ℝ) (γ : incidentTiles Γ o z.val) :
    Fin (affineVertices f).card :=
  (exists_unique_real_incident_index Γ C o hInv f hcenter hclosure hpoint hsub z hz γ).choose

lemma realIncidentIndex_spec (z : fundamentalDomain Γ C o)
    (hz : klein z ∈ (affineRegion f).extremePoints ℝ) (γ : incidentTiles Γ o z.val) :
    klein ((γ : Γ)⁻¹ • z.val) = orderedAffineVertex f (klein o) hcenter
      (realIncidentIndex Γ C o hInv f hcenter hclosure hpoint hsub z hz γ) :=
  (exists_unique_real_incident_index Γ C o hInv f hcenter hclosure hpoint hsub z hz γ)
    |>.choose_spec.1

lemma realIncidentIndex_injective [IsCancelSMul Γ ℍ] (z : fundamentalDomain Γ C o)
    (hz : klein z ∈ (affineRegion f).extremePoints ℝ) :
    Function.Injective (realIncidentIndex Γ C o hInv f hcenter hclosure hpoint hsub z hz) := by
  intro γ δ he
  have hh := (realIncidentIndex_spec Γ C o hInv f hcenter hclosure hpoint hsub z hz γ).trans
    ((congrArg (orderedAffineVertex f (klein o) hcenter) he).trans
      (realIncidentIndex_spec Γ C o hInv f hcenter hclosure hpoint hsub z hz δ).symm)
  exact Subtype.ext (inv_injective
    (IsCancelSMul.right_cancel (γ : Γ)⁻¹ (δ : Γ)⁻¹ z.val (klein_injective hh)))

/-- Neighbors may be IDEAL; only their original closed-disk action is used. -/
def realIncidentRays (z : fundamentalDomain Γ C o)
    (hz : klein z ∈ (affineRegion f).extremePoints ℝ) (γ : incidentTiles Γ o z.val) : ℂ × ℂ :=
  let j := realIncidentIndex Γ C o hInv f hcenter hclosure hpoint hsub z hz γ
  let p := orderedAffineVertex f (klein o) hcenter
  let g := Matrix.SpecialLinearGroup.mapGL ℝ ((γ : Γ) : SL(2, ℝ))
  (kleinAction g (p (finRotate (affineVertices f).card j)) - klein z,
    kleinAction g (p ((finRotate (affineVertices f).card).symm j)) - klein z)

lemma real_incident_pullback_cone_iff (z : fundamentalDomain Γ C o)
    (hz : klein z ∈ (affineRegion f).extremePoints ℝ) (γ : incidentTiles Γ o z.val)
    (x : ℂ) (hx : ‖x‖ ≤ 1) :
    kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ ((γ : Γ) : SL(2, ℝ)))⁻¹ x ∈
      affineVertexCone f (klein o) hcenter
        (realIncidentIndex Γ C o hInv f hcenter hclosure hpoint hsub z hz γ) ↔
      x - klein z ∈ positiveCone
        (realIncidentRays Γ C o hInv f hcenter hclosure hpoint hsub z hz γ).1
        (realIncidentRays Γ C o hInv f hcenter hclosure hpoint hsub z hz γ).2 := by
  let j := realIncidentIndex Γ C o hInv f hcenter hclosure hpoint hsub z hz γ
  let p := orderedAffineVertex f (klein o) hcenter
  let g := Matrix.SpecialLinearGroup.mapGL ℝ ((γ : Γ) : SL(2, ℝ))
  have hvertex : klein ((γ : Γ)⁻¹ • z.val) = p j :=
    realIncidentIndex_spec Γ C o hInv f hcenter hclosure hpoint hsub z hz γ
  have hn (k) : ‖p k‖ ≤ 1 := by
    simpa only [mem_closedBall, dist_zero_right] using
      hsub (orderedAffineVertex_extreme f (klein o) hcenter k).1
  have hbase : kleinAction g (p j) = klein z := by
    rw [← hvertex, kleinAction_klein]
    exact congrArg klein (smul_inv_smul (γ : Γ) z.val)
  have hi : kleinAction g (kleinAction g⁻¹ x) = x := by
    simpa only [inv_inv] using kleinAction_inv_closedDisk g⁻¹ (by simpa using hx)
  have he := kleinAction_cone_iff g (p j) (p (finRotate (affineVertices f).card j))
    (p ((finRotate (affineVertices f).card).symm j)) (kleinAction g⁻¹ x)
    (hvertex ▸ klein_norm_lt_one _) (hn _) (hn _)
    (by simpa using kleinAction_maps_closedDisk g⁻¹ (by simpa using hx))
  rw [hi, hbase] at he
  exact he.symm

variable (hcompact : IsCompact (affineRegion f))
include hcompact

/-- The ACTUAL inverse-tile corner germ uses pointwise real membership, not false
whole-region real-image equality. -/
lemma exists_real_incident_corner_radius (z : fundamentalDomain Γ C o)
    (hz : klein z ∈ (affineRegion f).extremePoints ℝ) (γ : incidentTiles Γ o z.val) :
    ∃ r : ℝ, 0 < r ∧ ∀ w ∈ ball z.val r,
      w ∈ (γ : Γ) • fundamentalDomain Γ C o ↔
        klein ((γ : Γ)⁻¹ • w) ∈ affineVertexCone f (klein o) hcenter
          (realIncidentIndex Γ C o hInv f hcenter hclosure hpoint hsub z hz γ) := by
  let j := realIncidentIndex Γ C o hInv f hcenter hclosure hpoint hsub z hz γ
  obtain ⟨a, ha, hlocal⟩ := exists_affine_corner_radius f hcompact (klein o) hcenter j
  let g : ℍ → ℂ := fun w => klein ((γ : Γ)⁻¹ • w)
  have hg : Continuous g := continuous_klein.comp
    ((OrbitSurface.isometry_action Γ (γ : Γ)⁻¹).continuous)
  have hzU : z.val ∈ g ⁻¹' ball (orderedAffineVertex f (klein o) hcenter j) a := by
    change klein ((γ : Γ)⁻¹ • z.val) ∈ ball (orderedAffineVertex f (klein o) hcenter j) a
    rw [realIncidentIndex_spec Γ C o hInv f hcenter hclosure hpoint hsub z hz γ]
    exact mem_ball_self ha
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp ((isOpen_ball.preimage hg).mem_nhds hzU)
  refine ⟨r, hr, ?_⟩
  intro w hw
  have hb : g w ∈ ball (orderedAffineVertex f (klein o) hcenter j) a := hball hw
  rw [mem_smul_set_iff_inv_smul_mem, hpoint]
  constructor
  · intro h
    have hm : g w ∈ affineRegion f ∩ ball (orderedAffineVertex f (klein o) hcenter j) a := ⟨h, hb⟩
    rw [hlocal] at hm
    exact hm.1
  · intro h
    have hm : g w ∈ affineVertexCone f (klein o) hcenter j ∩
        ball (orderedAffineVertex f (klein o) hcenter j) a := ⟨h, hb⟩
    rw [← hlocal] at hm
    exact hm.1

lemma realIncidentRays_cross_pos (z : fundamentalDomain Γ C o)
    (hz : klein z ∈ (affineRegion f).extremePoints ℝ) (γ : incidentTiles Γ o z.val) :
    0 < cross (realIncidentRays Γ C o hInv f hcenter hclosure hpoint hsub z hz γ).1
      (realIncidentRays Γ C o hInv f hcenter hclosure hpoint hsub z hz γ).2 := by
  let j := realIncidentIndex Γ C o hInv f hcenter hclosure hpoint hsub z hz γ
  let p := orderedAffineVertex f (klein o) hcenter
  let g := Matrix.SpecialLinearGroup.mapGL ℝ ((γ : Γ) : SL(2, ℝ))
  have hn (k) : ‖p k‖ ≤ 1 := by
    simpa only [mem_closedBall, dist_zero_right] using
      hsub (orderedAffineVertex_extreme f (klein o) hcenter k).1
  have hvertex : klein ((γ : Γ)⁻¹ • z.val) = p j :=
    realIncidentIndex_spec Γ C o hInv f hcenter hclosure hpoint hsub z hz γ
  have hbase : kleinAction g (p j) = klein z := by
    rw [← hvertex, kleinAction_klein]
    exact congrArg klein (smul_inv_smul (γ : Γ) z.val)
  have hdet : g.val.det = 1 := by simp [g]
  have h := (kleinAction_orient_sign_closed g (p j)
    (p (finRotate (affineVertices f).card j))
    (p ((finRotate (affineVertices f).card).symm j)) (hn _) (hn _) (hn _)).1.mpr
      (by simpa only [hdet, one_pow, one_mul, orient, p] using
        affine_corner_cross_pos f hcompact (klein o) hcenter j)
  rw [hbase] at h
  exact h

end WP.Geometry.HyperbolicModel.ConvexDomain
