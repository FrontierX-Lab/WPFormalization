import Papers.WP.Proof.Geometry.ActualDirichletTileIncidence

noncomputable section
open scoped UpperHalfPlane MatrixGroups Pointwise Topology
open Set Metric

namespace WP.Geometry.HyperbolicDirichlet

/-- A genuine neighborhood meets exactly the tiles incident to the actual point.
Finite candidates come from original bounded movers, and nonincident closed tiles are excluded. -/
theorem exists_incident_tile_radius (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
    (o z : ℍ) : ∃ ε : ℝ, 0 < ε ∧ ∀ γ : Γ,
      (ball z ε ∩ dirichletTile Γ o γ).Nonempty ↔ γ ∈ incidentTiles Γ o z := by
  classical
  let bad := (localMovers Γ o (dist o z + 1)).filter (fun γ => z ∉ dirichletTile Γ o γ)
  let U : Set ℍ := ball z 1 ∩ ⋂ γ : bad, (dirichletTile Γ o (γ : Γ))ᶜ
  have hopen : IsOpen U := isOpen_ball.inter
    (isOpen_iInter_of_finite (fun γ => (isClosed_dirichletTile Γ o (γ : Γ)).isOpen_compl))
  have hz : z ∈ U := by
    refine ⟨by simp, mem_iInter.mpr ?_⟩
    intro γ
    exact (Finset.mem_filter.mp γ.2).2
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (hopen.mem_nhds hz)
  refine ⟨ε, hε, ?_⟩
  intro γ
  constructor
  · rintro ⟨w, hw, htile⟩
    have hwU := hball hw
    have hcandidate : γ ∈ localMovers Γ o (dist o z + 1) :=
      (mem_localMovers Γ o (dist o z + 1) γ).mpr
        (tile_meets_unitBall_displacement Γ o z γ ⟨w, hwU.1, htile⟩)
    by_contra hn
    have hnot : z ∉ dirichletTile Γ o γ := by simpa only [mem_incidentTiles] using hn
    have hbad : γ ∈ bad := Finset.mem_filter.mpr ⟨hcandidate, hnot⟩
    exact (mem_iInter.mp hwU.2 ⟨γ, hbad⟩) htile
  · intro hγ
    exact ⟨z, by simpa using hε, (mem_incidentTiles Γ o z γ).mp hγ⟩

/-- The original nearest-orbit coverage becomes an exact finite cover of this true ball. -/
theorem ball_eq_incident_tile_pieces (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
    (o z : ℍ) (ε : ℝ)
    (hstar : ∀ γ : Γ, (ball z ε ∩ dirichletTile Γ o γ).Nonempty ↔ γ ∈ incidentTiles Γ o z) :
    ball z ε = ⋃ γ : incidentTiles Γ o z, ball z ε ∩ dirichletTile Γ o (γ : Γ) := by
  ext w
  constructor
  · intro hw
    obtain ⟨γ, hγ⟩ := exists_mem_translate_dirichletCell Γ o w
    apply mem_iUnion.mpr
    exact ⟨⟨γ, (hstar γ).mp ⟨w, hw, hγ⟩⟩, hw, hγ⟩
  · intro hw
    obtain ⟨γ, hγ⟩ := mem_iUnion.mp hw
    exact hγ.1

/-- The same finite tile star cuts every subset of the actual neighborhood, without
assuming any local tiling or polygon presentation. -/
theorem subset_eq_incident_tile_pieces (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
    (o z : ℍ) (ε : ℝ)
    (hstar : ∀ γ : Γ, (ball z ε ∩ dirichletTile Γ o γ).Nonempty ↔ γ ∈ incidentTiles Γ o z)
    (A : Set ℍ) (hA : A ⊆ ball z ε) :
    A = ⋃ γ : incidentTiles Γ o z, A ∩ dirichletTile Γ o (γ : Γ) := by
  ext w
  constructor
  · intro hw
    obtain ⟨γ, hγ⟩ := exists_mem_translate_dirichletCell Γ o w
    apply mem_iUnion.mpr
    exact ⟨⟨γ, (hstar γ).mp ⟨w, hA hw, hγ⟩⟩, hw, hγ⟩
  · intro hw
    obtain ⟨γ, hγ⟩ := mem_iUnion.mp hw
    exact hγ.1

end WP.Geometry.HyperbolicDirichlet
