import Papers.WP.Proof.Local.MarkedArmEdge

/-! Integrability and exact site moments of the remaining arm. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped ENNReal

namespace WP.V5.Brownian.BC.OrdinaryOffspring.MarkedSpatialShape
open Common VertexRoot CyclicReroot WP.V5.Brownian.BC.Geometry OrdinarySpatialCylinder


def armLaw (u v : List ℕ) (a : ℝ) (z : Site) :=
  markedSiteLaw (armWeight a) (armPaths u v) z

theorem arm_integrable {u v : List ℕ} (hu : u <+: v) (a : ℝ) (z : Site)
    (hz : ordinaryMarkedOffspringWeight z.2 ≠ 0) (r : ℕ) :
    Integrable (fun y => |y| ^ (r+1)) (armLaw u v a z) := by
  unfold armLaw markedSiteLaw markedEdgeLaw
  rw [integrable_map_measure (by fun_prop)
    (measurable_pathFirstEdges _ _ _).aemeasurable]
  have h := ((edge_integrable_abs r v z hz).sub
    (edge_integrable_abs r u z hz)).const_mul (|a| ^ (r+1))
  simpa only [Function.comp_def,arm_site u v a z,abs_mul,mul_pow,arm_power hu z,
    Pi.sub_apply] using h

theorem arm_integral {u v : List ℕ} (hu : u <+: v) (a : ℝ) (z : Site)
    (hz : ordinaryMarkedOffspringWeight z.2 ≠ 0) (r : ℕ) :
    (∫ y, |y| ^ (r+1) ∂armLaw u v a z) = |a| ^ (r+1) *
      (siteMoment r v z - siteMoment r u z) := by
  unfold armLaw markedSiteLaw markedEdgeLaw
  rw [integral_map (measurable_pathFirstEdges _ _ _).aemeasurable (by fun_prop)]
  simp only [arm_site u v a z,abs_mul,mul_pow,arm_power hu z]
  rw [integral_const_mul,integral_sub (edge_integrable_abs r v z hz)
    (edge_integrable_abs r u z hz),siteMoment_eq,siteMoment_eq]

theorem arm_controlled {u v : List ℕ} (hu : u <+: v) (a : ℝ) (z : Site)
    (hz : ordinaryMarkedOffspringWeight z.2 ≠ 0) (n : ℕ) :
    SpatialSum.Controlled n (armLaw u v a z) := by
  refine ⟨markedEdge_probability _ _ _ _ hz,?_,markedEdge_center _ _ _ _ hz,
    arm_integrable hu a z hz 1,arm_integrable hu a z hz (n+1)⟩
  apply (integrable_norm_iff (by fun_prop : AEStronglyMeasurable (fun x : ℝ => x)
    (armLaw u v a z))).mp
  simpa only [Real.norm_eq_abs,Nat.zero_add,pow_one] using arm_integrable hu a z hz 0

end WP.V5.Brownian.BC.OrdinaryOffspring.MarkedSpatialShape
