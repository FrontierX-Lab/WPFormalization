import Papers.WP.Proof.Geometry.ActualDenseSimpleL1.DisjointTuples

/-! Finiteness is obtained from the actual disjoint tuple catalogue,
including nested configurations, at every fixed physical length. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open scoped ENNReal
universe u v w z
namespace WP.V5.DenseSimple
open WP.External WP.RandomGeometry
variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
  {H : HyperbolicCurveGeometry.{u, v, w} G}
  (T : MulticurveTopology.{u, v, w, z} G H) {g n r : ℕ}

theorem actual_star_remainder_finite (hg : 1 ≤ g)
    (X : G.Moduli g n (fun _ => 0)) (k : Fin r → ℕ) (L : ℝ)
    (F : (Fin r → ℝ) → ℝ≥0∞) (hF : ∀ x, F x ≠ ⊤)
    (hcut : ∀ x, ¬(∀ i, x i ≤ L) → F x = 0) :
    generalPlanarStarWindowSum T g n r k F X ≠ ⊤ ∧
      generalPlanarRemainderWindowSum T g n r k F X ≠ ⊤ := by
  have he := disjoint_star_remainder T hg X k L F hcut
  rw [tsum_fintype] at he
  apply ENNReal.add_ne_top.mp
  rw [←he]
  exact ENNReal.sum_ne_top.mpr (fun _ _ => hF _)

end WP.V5.DenseSimple
