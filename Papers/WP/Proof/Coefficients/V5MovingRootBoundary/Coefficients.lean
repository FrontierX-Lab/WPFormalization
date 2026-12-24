import Papers.WP.Proof.Coefficients.V5MovingRootBoundary.Volumes
import Papers.WP.Proof.Coefficients.V5CompactParentSignedShifts.Marked

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 0
noncomputable section
open scoped BigOperators Topology
universe u v
namespace WP.V5.Stage1.MovingRoot
open Set Filter WP.External WP.RandomGeometry
open WP.V5.Stage1.BoundaryGraph WP.V5.Stage1.GraphCoefficient

/-- Literal actual bounded root coefficient with the EXACT parent n/signed
saddle/marking normalization and computed parent boundary profile. The
nonnegative index is used here; actual cap convolutions keep their own
original support indicator for impossible negative extraction indices. -/
def normalizedMovingRoot (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    (g n a0 c : ℕ) (L : Fin c → ℝ) : ℝ :=
  boundaryCoefficient P G g c L (n-a0) /
    ((n : ℝ)^(c-1)*primitiveSaddleX g n^((a0 : ℤ)-(c : ℤ))*
      realCoeff (iteratedDeriv 1 (Phi P g)) (n-1)*parentBoundaryProduct g n L)

/-- Exact actual coefficient factorization into a geometric boundary ratio
and the numerical Phi root-marking ratio. Neither factor is a source field. -/
theorem normalized_moving_root_factor (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    (g n a0 c : ℕ) (hc : 1 ≤ c) (hg : 1 ≤ g) (L : Fin c → ℝ) :
    normalizedMovingRoot P G g n a0 c L=
      movingRootRatio P G g n c L (n-a0)*
        (realCoeff (iteratedDeriv c (Phi P g)) (n-a0)/
          ((n : ℝ)^(c-1)*primitiveSaddleX g n^((a0 : ℤ)-(c : ℤ))*
            realCoeff (iteratedDeriv 1 (Phi P g)) (n-1))) := by
  have hcoef := marked_coefficient_pos P g c (n-a0) hc (by unfold Stable;omega)
  unfold normalizedMovingRoot movingRootRatio
  field_simp [hcoef.ne']

/-- TRUE SAME-G bounded root coefficient equivalent on compact parent
saddles, c=1/2 and ALL fixed inherited counts including the forward cases.
Lengths vary throughout the complete physical box; the target error is
proved from actual boundary and numerical producers, never assumed. -/
theorem normalized_moving_root_tendsto_one (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    (gs ns : ℕ → ℕ) (hg : Tendsto gs atTop atTop) (hn : Tendsto ns atTop atTop)
    (a b : ℝ) (ha : 0<a) (hb : b<xCritical)
    (hx : ∀ᶠ j in atTop, primitiveSaddleX (gs j) (ns j)∈Icc a b)
    (a0 c : ℕ) (hc : c=1 ∨ c=2) (L0 : ℝ) (hL0 : 0≤L0)
    (Ls : ℕ → Fin c → ℝ) (hL : ∀ j i, Ls j i∈Icc (0 : ℝ) L0) :
    Tendsto (fun j => normalizedMovingRoot P G (gs j) (ns j) a0 c (Ls j)) atTop (𝓝 (1 : ℝ)) := by
  have hc1 : 1≤c := by omega
  have hboundary := moving_root_ratio_tendsto_one P G gs ns hg hn a0 c hc1 L0 hL0 Ls hL
  have hmarked := WP.V5.Stage1.CompactParent.actual_compact_marked_root P gs ns hg hn a b ha hb hx a0 c hc
  have ht := hboundary.mul hmarked
  simp only [one_mul] at ht
  apply ht.congr'
  filter_upwards [hg.eventually_ge_atTop 1] with j hgj
  exact (normalized_moving_root_factor P G (gs j) (ns j) a0 c hc1 hgj (Ls j)).symm

end WP.V5.Stage1.MovingRoot
