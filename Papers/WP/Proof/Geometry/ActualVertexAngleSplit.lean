import Papers.WP.Proof.Geometry.ActualDirichletCenterAngleSum

noncomputable section
open scoped UpperHalfPlane MatrixGroups
open Set InnerProductGeometry
open WP.Geometry.HyperbolicGaussBonnet WP.Geometry.HyperbolicModel
open WP.Geometry.EuclideanConvexFan

namespace WP.Geometry.HyperbolicGaussBonnet

/-- The actual center direction is a strictly positive combination of the two genuine
neighbor edge directions at this vertex, before applying its own inverse derivative. -/
theorem vertex_center_strict_positive_cone_aux {m : ℕ} (p : Fin (m + 3) → ℂ)
    (hp : StrictConvexCycle p) (c : ℂ)
    (hc : ∀ i, 0 < orient (p i) (p (finRotate (m + 3) i)) c) (i : Fin (m + 3)) :
    ∃ s t : ℝ, 0 < s ∧ 0 < t ∧ c - p i =
      s • (p (finRotate (m + 3) i) - p i) + t • (p ((finRotate (m + 3)).symm i) - p i) := by
  let ρ := finRotate (m + 3)
  have hprev := hc (ρ.symm i)
  rw [show finRotate (m + 3) (ρ.symm i) = i from ρ.apply_symm_apply i,
    orient_cyclic] at hprev
  have hne := centerMap_rotate_prev_distinct i
  have hcorner := hp i (ρ.symm i) hne.1 hne.2
  refine ⟨_, _, div_pos hprev hcorner, div_pos (hc i) hcorner, ?_⟩
  exact cross_positive_cone_identity (p (ρ i) - p i) (c - p i)
    (p (ρ.symm i) - p i) hcorner.ne'

/-- A pointwise cone identity: the map here can be the actual inverse differential at
this particular vertex, and is not required to equal a map at another vertex. -/
theorem vertexMap_center_split_aux {m : ℕ} (p : Fin (m + 3) → ℂ) (hp : StrictConvexCycle p)
    (c : ℂ) (hc : ∀ i, 0 < orient (p i) (p (finRotate (m + 3) i)) c)
    (i : Fin (m + 3)) (L : ℂ →ₗ[ℝ] ℂ) (hL : Function.Injective L) :
    angle (L (c - p i)) (L (p ((finRotate (m + 3)).symm i) - p i)) +
      angle (L (c - p i)) (L (p (finRotate (m + 3) i) - p i)) =
        angle (L (p ((finRotate (m + 3)).symm i) - p i))
          (L (p (finRotate (m + 3) i) - p i)) := by
  let ρ := finRotate (m + 3)
  obtain ⟨s, t, hs, ht, hrep⟩ := vertex_center_strict_positive_cone_aux p hp c hc i
  have hb : c - p i ≠ 0 := by
    intro hz
    have h := hc i
    rw [sub_eq_zero.mp hz] at h
    simp [orient] at h
  have hLb : L (c - p i) ≠ 0 := fun he => hb (hL (he.trans (map_zero L).symm))
  have hmem : L (c - p i) ∈ Submodule.span NNReal
      {L (p (ρ i) - p i), L (p (ρ.symm i) - p i)} := by
    rw [Submodule.mem_span_pair]
    refine ⟨⟨s, hs.le⟩, ⟨t, ht.le⟩, ?_⟩
    change s • L (p (ρ i) - p i) + t • L (p (ρ.symm i) - p i) = L (c - p i)
    simpa only [map_add, map_smul] using (congrArg L hrep).symm
  have he := angle_eq_angle_add_add_angle_add_of_mem_span hLb hmem
  rw [angle_comm (L (c - p i)) (L (p (ρ i) - p i)),
    angle_comm (L (p (ρ.symm i) - p i)) (L (p (ρ i) - p i))]
  linarith

theorem vertexMap_center_split {n : ℕ} (hn : 3 ≤ n) (p : Fin n → ℂ) (hp : StrictConvexCycle p)
    (c : ℂ) (hc : ∀ i, 0 < orient (p i) (p (finRotate n i)) c)
    (i : Fin n) (L : ℂ →ₗ[ℝ] ℂ) (hL : Function.Injective L) :
    angle (L (c - p i)) (L (p ((finRotate n).symm i) - p i)) +
      angle (L (c - p i)) (L (p (finRotate n i) - p i)) =
        angle (L (p ((finRotate n).symm i) - p i)) (L (p (finRotate n i) - p i)) := by
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hn
  have he : n = m + 3 := by omega
  clear hm
  subst n
  exact vertexMap_center_split_aux p hp c hc i L hL

end WP.Geometry.HyperbolicGaussBonnet

namespace WP.Geometry.HyperbolicDirichlet

/-- Actual original polygon-vertex angle. Finite vertices use their own original inverse
Klein derivative; the accepted norm-one ideal convention is zero. -/
def actualDirichletVertexAngle (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
    [IsCancelSMul Γ ℍ] (o : ℍ) (F : Finset Γ)
    (hD : dirichletCell Γ o = finiteDirichletRegion Γ o F)
    (i : Fin (dirichletVertices Γ o F).card) : ℝ :=
  closedDiskVertexAngle (orderedDirichletVertex Γ o F hD i)
    (orderedDirichletVertex Γ o F hD ((finRotate (dirichletVertices Γ o F).card).symm i))
    (orderedDirichletVertex Γ o F hD (finRotate (dirichletVertices Γ o F).card i))

/-- The two actual fan endpoint angles at the same actual vertex assemble into that
vertex's own genuine angle. No inverse derivative is evaluated at a norm-one ideal point. -/
theorem actual_dirichlet_vertex_angle_split (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
    [IsCancelSMul Γ ℍ] (hf : OrbitSurface.area Γ univ ≠ ⊤) (o : ℍ) (F : Finset Γ)
    (hD : dirichletCell Γ o = finiteDirichletRegion Γ o F)
    (i : Fin (dirichletVertices Γ o F).card) :
    closedDiskVertexAngle (orderedDirichletVertex Γ o F hD i) (klein o)
        (orderedDirichletVertex Γ o F hD ((finRotate (dirichletVertices Γ o F).card).symm i)) +
      closedDiskVertexAngle (orderedDirichletVertex Γ o F hD i) (klein o)
        (orderedDirichletVertex Γ o F hD (finRotate (dirichletVertices Γ o F).card i)) =
          actualDirichletVertexAngle Γ o F hD i := by
  let p := orderedDirichletVertex Γ o F hD
  have hnorm : ‖p i‖ ≤ 1 :=
    dirichletVertices_norm_le_one Γ hf o F hD _ (dirichletVertexEnumeration Γ o F hD i).2
  by_cases hfinite : ‖p i‖ < 1
  · let q := kleinHomeomorph.symm ⟨p i, by
      simpa only [Metric.mem_ball, dist_zero_right] using hfinite⟩
    have hq : klein q = p i := congrArg Subtype.val (kleinHomeomorph.apply_symm_apply _)
    have he := vertexMap_center_split (three_le_dirichletVertices_card Γ hf o F hD) p
      (actual_dirichlet_strict_convex_cycle Γ hf o F hD) (klein o)
      (actual_dirichlet_center_strict_side Γ hf o F hD) i
      (closedKleinTangentMap q) (closedKleinTangentMap_injective q)
    unfold actualDirichletVertexAngle
    change closedDiskVertexAngle (p i) _ _ + closedDiskVertexAngle (p i) _ _ =
      closedDiskVertexAngle (p i) _ _
    rw [← hq, closedDiskVertexAngle_klein, closedDiskVertexAngle_klein, closedDiskVertexAngle_klein]
    simp only [canonicalKleinAngle_eq, hq]
    exact he
  · have hideal : ‖p i‖ = 1 := le_antisymm hnorm (le_of_not_gt hfinite)
    unfold actualDirichletVertexAngle
    change closedDiskVertexAngle (p i) _ _ + closedDiskVertexAngle (p i) _ _ =
      closedDiskVertexAngle (p i) _ _
    rw [closedDiskVertexAngle_ideal _ _ _ hideal, closedDiskVertexAngle_ideal _ _ _ hideal,
      closedDiskVertexAngle_ideal _ _ _ hideal, add_zero]

end WP.Geometry.HyperbolicDirichlet
