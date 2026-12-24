import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicManyPositions
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicManyLimit

/-! The actual joint moment converges to the signed sample of the whole compact pencil. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic

open WP.External Cutting WP.V5.GenuineChildCut WP.Analysis.DifferentialPolynomials
open Descendant Physical Physical.Weak Drop.MeasuredCut Quintic
open Filter
open scoped _root_.Topology

open Set
open ComplexEtale Forget Pieces Forget.Descent
open Collision (stable_succ)
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Statements WP.V5.Local.Representation
open WP.V5.Local.Joint WPSource WP.V5.Local.BorderedSource WP.V5.BoundaryRelabelProposal
open Physical.Holonomy.Goldman.Periods Physical.SmoothCurves
open BorderedWP Origin Physical.Surgery Physical.Boundary

open WP.Geometry.Cohomology
open Drop ManyCap JointCap OpenSmoothChartArrows
open Graft PairList Sweep Physical.Surgery Leading Leading.Fixed Function
open MeasureTheory WP.External.TopPairing
attribute [local instance] finiteType

variable {g n m : ℕ} {hr : 2 < 2 * g + (n + m)} {t : Fin (n + m)} {a : ℝ}
    (e : Fin (m + 1) ↪ Fin n)
local notation "I₀" => Fin (Exists.choose (finite hr))
local notation "i₀" l:max => Cutoff.target (FiniteCover.piece (Drop.cover hr) l)
local notation "V" => RealModel (WP.dimension g (n + (m + 1)))

theorem many_physical_limit (hg : 3 ≤ g) (K : MeasuredCut hr t a)
    (hK : ActualReflection (stable_succ hr) K.J) (hN : GoodPotential (stable_succ hr) K.N)
    (ε : Fin (m + 1) → ℝ) (k : Fin (m + 1) → ℕ)
    (hd : ∀ j, k j < WP.dimension g (n + (m + 1))) :
    Tendsto (manyBase hg e K k) (𝓝[>] 0)
      (𝓝 ((-1 : ℝ) ^ (m + 1) * HighCap.sample (WP.dimension g (n + (m + 1))) k
        (fun j => K.completeMass
          (∑ i, node (j i) • ManyCap.cap hr i (e i) (ε i))))) := by
  choose L hL hT hM hS using fun i =>
    common_sweeps hr (by omega) (ManyCap.old m (e i)) K.positive K.small
  have ht := K.many_raw_limit (ManyCap.old m ∘ e) L (positions n) hK hN hL hM
    (positions_injective n m) (positions_disjoint e) ε k hd
  apply ht.congr
  exact fun s => (many_base_raw e hg K k s).symm

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic
