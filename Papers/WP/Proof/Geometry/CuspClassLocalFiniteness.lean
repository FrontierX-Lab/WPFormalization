import Papers.WP.Proof.Geometry.CuspClassDeformations

/-! Compact pieces of an arbitrary old hyperbolic quotient meet only finitely
many actual cusp disks at a fixed buffered depth. -/

noncomputable section
set_option autoImplicit false
open Set Metric Filter Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.Geometry.HyperbolicCusps
open HyperbolicModel

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

omit [IsCancelSMul Γ ℍ] in
/-- A ball about a point of a projected displacement sublevel stays inside
the larger sublevel, with the exact additive margin in the cutoff. -/
theorem ball_subset_cuspRegion_of_mem {e E : ℝ} (γ : Γ) {x : OrbitSurface Γ}
    (hx : x ∈ cuspRegion Γ e γ) : ball x (E-e) ⊆ cuspRegion Γ E γ := by
  obtain ⟨u,hu,rfl⟩ := hx
  intro y hy
  rw [← OrbitSurface.image_ball_projection] at hy
  obtain ⟨v,hv,rfl⟩ := hy
  refine ⟨v,?_,rfl⟩
  change dist u ((γ : SL(2, ℝ)) • u) < 2*e at hu
  change dist v ((γ : SL(2, ℝ)) • v) < 2*E
  have h := dist_triangle4 v u ((γ : SL(2, ℝ)) • u) ((γ : SL(2, ℝ)) • v)
  rw [(isometry_smul ℍ (γ : SL(2, ℝ))).dist_eq u v,dist_comm u v] at h
  have hv' := mem_ball.mp hv
  linarith

/-- At most one original deep closed cusp tail meets the old ball of radius
`1/4 - e` about any given point. No global finiteness hypothesis is used. -/
theorem deep_cusp_tails_touching_old_ball_subsingleton (e : ℝ)
    (x : OrbitSurface Γ) :
    {c : ParabolicCuspClass Γ |
      (closure (cuspClassRegionAt Γ e c) ∩ ball x (1/4-e)).Nonempty}.Subsingleton := by
  have hOuter : ∀ c : ParabolicCuspClass Γ,
      (closure (cuspClassRegionAt Γ e c) ∩ ball x (1/4-e)).Nonempty →
        x ∈ cuspClassRegionAt Γ (1/4) c := by
    intro c hc
    obtain ⟨y,hy,hy'⟩ := hc
    have hNear : 0 < 1/4-e-dist y x := by linarith [mem_ball.mp hy']
    obtain ⟨z,hz,hzy⟩ := (Metric.mem_closure_iff.mp hy) _ hNear
    have hzx : x ∈ ball z (1/4-e) := by
      apply mem_ball.mpr
      have h := dist_triangle x y z
      rw [dist_comm x y] at h
      linarith
    rw [cuspClassRegionAt_representative] at hz ⊢
    exact ball_subset_cuspRegion_of_mem Γ (cuspClassPrimitive Γ c).val hz hzx
  intro c hc d hd
  by_contra hne
  exact Set.disjoint_left.mp (cuspClassQuarterRegions_pairwiseDisjoint Γ hne)
    (hOuter c hc) (hOuter d hd)

/-- The entire actual family of deep closed cusp tails is locally finite on
an arbitrary original quotient, including the noncofinite native BC groups. -/
theorem locallyFinite_deep_cusp_tails {e : ℝ} (he : e < 1/4) :
    LocallyFinite (fun c : ParabolicCuspClass Γ => closure (cuspClassRegionAt Γ e c)) := by
  intro x
  refine ⟨ball x (1/4-e),ball_mem_nhds _ (sub_pos.mpr he),?_⟩
  exact (deep_cusp_tails_touching_old_ball_subsingleton Γ e x).finite

/-- Only finitely many original deep cusp tails can meet a compact portion
of the old quotient. In particular it holds for each compact old truncation
visited by the path replacement in Appendix N.2. -/
theorem finite_deep_cusp_tails_meeting_compact {e : ℝ} (he : e < 1/4)
    {K : Set (OrbitSurface Γ)} (hK : IsCompact K) :
    {c : ParabolicCuspClass Γ | (closure (cuspClassRegionAt Γ e c) ∩ K).Nonempty}.Finite :=
  (locallyFinite_deep_cusp_tails Γ he).finite_nonempty_inter_compact hK

end WP.Geometry.HyperbolicCusps
