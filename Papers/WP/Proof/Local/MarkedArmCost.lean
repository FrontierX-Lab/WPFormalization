import Papers.WP.Proof.Local.MarkedArmLaw

/-! Two endpoint differences give the exact cost along an ancestral arm. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped ENNReal

namespace WP.V5.Brownian.BC.OrdinaryOffspring.MarkedSpatialShape
open Common VertexRoot CyclicReroot WP.V5.Brownian.BC.Geometry OrdinarySpatialCylinder


def armCost (s : MarkedSpatialShape) (n : ℕ) (u v : List ℕ) (a : ℝ) :=
  |a| ^ 2 * (s.pathMoment 1 v - s.pathMoment 1 u) +
    |a| ^ (n+2) * (s.pathMoment (n+1) v - s.pathMoment (n+1) u)

theorem cost_arm (s : MarkedSpatialShape) (hs : originalOrdinaryMarkedWordLaw {s.code} ≠ 0)
    {u v : List ℕ} (hu : u <+: v) (a : ℝ) (n : ℕ) :
    ((s.siteMeasures (armWeight a) (armPaths u v)).map (SpatialSum.cost n)).sum =
      s.armCost n u v a := by
  have hm (z : Site) (hz : z ∈ s.sites []) :
      SpatialSum.cost n (armLaw u v a z) =
      |a| ^ 2 * (siteMoment 1 v z - siteMoment 1 u z) +
        |a| ^ (n+2) * (siteMoment (n+1) v z - siteMoment (n+1) u z) := by
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hz
    have h := s.site_positive [] hs i
    rw [SpatialSum.cost,integral_add (arm_integrable hu a _ h 1)
      (arm_integrable hu a _ h (n+1)),arm_integral hu _ _ h 1,arm_integral hu _ _ h (n+1)]
  unfold siteMeasures armCost pathMoment
  rw [List.map_map]
  generalize s.sites [] = zs at hm ⊢
  induction zs with
  | nil => simp
  | cons z zs ih =>
    have ht := ih fun w hw => hm _ (List.mem_cons_of_mem _ hw)
    simp only [List.map_cons,List.sum_cons,ht]
    rw [show (SpatialSum.cost n ∘ markedSiteLaw (armWeight a) (armPaths u v)) z =
      SpatialSum.cost n (armLaw u v a z) from rfl,hm z List.mem_cons_self]
    ring

theorem arm_control_all (s : MarkedSpatialShape)
    (hs : originalOrdinaryMarkedWordLaw {s.code} ≠ 0)
    {u v : List ℕ} (hu : u <+: v) (a : ℝ) (n : ℕ) :
    ∀ μ ∈ s.siteMeasures (armWeight a) (armPaths u v), SpatialSum.Controlled n μ := by
  intro μ hμ
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hμ
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hz
  exact arm_controlled hu a _ (s.site_positive [] hs i) n

end WP.V5.Brownian.BC.OrdinaryOffspring.MarkedSpatialShape
