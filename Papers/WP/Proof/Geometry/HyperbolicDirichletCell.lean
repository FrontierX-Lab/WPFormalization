import Papers.WP.Proof.Geometry.HyperbolicBoundedDeckElements
import Papers.WP.Proof.Geometry.HyperbolicMetric

noncomputable section
open scoped UpperHalfPlane MatrixGroups Pointwise Topology
open Set Metric

namespace WP.Geometry.HyperbolicDirichlet

/-- The actual closed Dirichlet cell for the original discrete SL₂ action. -/
def dirichletCell (Γ : Subgroup SL(2, ℝ)) (o : ℍ) : Set ℍ :=
  {z | ∀ γ : Γ, dist z o ≤ dist z (γ • o)}

/-- All actual movers which can affect the radius-R part of the same cell. -/
def boundedMovers (Γ : Subgroup SL(2, ℝ)) (o : ℍ) (R : ℝ) : Set Γ :=
  {γ | dist o (γ • o) ≤ 2 * R}

theorem boundedMovers_finite (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
    (o : ℍ) (R : ℝ) : (boundedMovers Γ o R).Finite :=
  HyperbolicModel.FreeLoops.finite_bounded_deck_displacement Γ o (2 * R)

def localMovers (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] (o : ℍ) (R : ℝ) : Finset Γ :=
  (boundedMovers_finite Γ o R).toFinset

@[simp] theorem mem_localMovers (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
    (o : ℍ) (R : ℝ) (γ : Γ) : γ ∈ localMovers Γ o R ↔ dist o (γ • o) ≤ 2 * R := by
  simp only [localMovers, Set.Finite.mem_toFinset, boundedMovers, mem_ofPred_eq]

theorem outside_movers_strict (Γ : Subgroup SL(2, ℝ)) (o z : ℍ) (R : ℝ)
    (hz : z ∈ closedBall o R) (γ : Γ) (hγ : γ ∉ boundedMovers Γ o R) :
    dist z o < dist z (γ • o) := by
  have hz' : dist z o ≤ R := hz
  have hγ' : 2 * R < dist o (γ • o) := lt_of_not_ge hγ
  have ht := dist_triangle o z (γ • o)
  rw [dist_comm o z] at ht
  linarith

theorem mem_dirichletCell_iff_local (Γ : Subgroup SL(2, ℝ)) (o z : ℍ) (R : ℝ)
    (hz : z ∈ closedBall o R) :
    z ∈ dirichletCell Γ o ↔ ∀ γ ∈ boundedMovers Γ o R, dist z o ≤ dist z (γ • o) := by
  constructor
  · exact fun h γ _ => h γ
  · intro h γ
    by_cases hγ : γ ∈ boundedMovers Γ o R
    · exact h γ hγ
    · exact (outside_movers_strict Γ o z R hz γ hγ).le

/-- The radius-R cell is cut out by precisely the original inequalities
for the actual finite set of movers of displacement at most 2R. -/
theorem dirichletCell_inter_closedBall (Γ : Subgroup SL(2, ℝ)) (o : ℍ) (R : ℝ) :
    dirichletCell Γ o ∩ closedBall o R =
      closedBall o R ∩ {z | ∀ γ ∈ boundedMovers Γ o R, dist z o ≤ dist z (γ • o)} := by
  ext z
  constructor
  · exact fun hz => ⟨hz.2, (mem_dirichletCell_iff_local Γ o z R hz.2).mp hz.1⟩
  · exact fun hz => ⟨(mem_dirichletCell_iff_local Γ o z R hz.1).mpr hz.2, hz.1⟩

theorem dirichletCell_inter_closedBall_finset (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
    (o : ℍ) (R : ℝ) :
    dirichletCell Γ o ∩ closedBall o R =
      closedBall o R ∩ {z | ∀ γ ∈ localMovers Γ o R, dist z o ≤ dist z (γ • o)} := by
  rw [dirichletCell_inter_closedBall]
  simp only [mem_localMovers, boundedMovers, mem_ofPred_eq]

theorem isClosed_dirichletCell (Γ : Subgroup SL(2, ℝ)) (o : ℍ) :
    IsClosed (dirichletCell Γ o) := by
  have he : dirichletCell Γ o = ⋂ γ : Γ, {z : ℍ | dist z o ≤ dist z (γ • o)} := by
    ext z
    simp only [dirichletCell, mem_ofPred_eq, mem_iInter]
  rw [he]
  exact isClosed_iInter (fun _ => isClosed_le (by fun_prop) (by fun_prop))

theorem center_mem_dirichletCell (Γ : Subgroup SL(2, ℝ)) (o : ℍ) :
    o ∈ dirichletCell Γ o := by intro γ; simp only [dist_self]; exact dist_nonneg

theorem isCompact_dirichletCell_inter_closedBall (Γ : Subgroup SL(2, ℝ)) (o : ℍ) (R : ℝ) :
    IsCompact (dirichletCell Γ o ∩ closedBall o R) :=
  (isCompact_closedBall o R).inter_left (isClosed_dirichletCell Γ o)

end WP.Geometry.HyperbolicDirichlet
