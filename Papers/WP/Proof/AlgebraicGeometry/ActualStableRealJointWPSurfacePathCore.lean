import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSurfacePathWeights

/-! The total-space chart and its inverse over every disk of the central fibre. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter Metric Set
open scoped Manifold ContDiff Topology

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
namespace Surface.Variation

open ComplexEtale ComplexEtale.Forget ComplexEtale.Forget.Fibre
open WP.Geometry.Prestable
open Collision (stable_succ dimension_succ)

attribute [local instance] finiteType
local notation "K₀" => Spec (CommRingCat.of ℂ)
variable {g n : ℕ} {hr : 2 < 2 * g + n}

variable {j : Index (families hr)} {x : Model (WP.dimension g n)}
  (hx : x ∈ (domains hr j).coordinates.domain)
  [Smooth ((domains hr).curve j x).prestable.projection]
  (S : System (Drop.forget hr) ((domains hr).curve j x))
  (i k : Fin S.size) {z v : ℂ}
local notation "Y" => Pieces.curve (domains hr) j x
local notation "X" => Surface hr Y
local notation "V" => Model (WP.dimension g n)
local notation "base" => StableMarkedFamilyOver.family (Pieces.family (domains hr) j)
local notation "pr" => PointedPrestableFamily.projection (StableMarkedCurveFamily.prestable base)
local notation "X₀" => PointedPrestableFamily.curve (StableMarkedCurveFamily.prestable base)
local notation "place" => Point X₀
local notation "coords" => FramedChart.coordinates (domains hr j)
local notation "π₀" => pullback.fst pr (LocalChart.point coords x)
local notation "p" i:max => parametrization hr (S.disk i)
local notation "r" i:max => Disk.r (Disk.small (System.disk S i))
local notation "H" i:max => Patch.familyPoint (S.patch i) (comparisons hr) hx
  (dimension_succ hr) (atlas hr) (atlas (stable_succ hr))
local notation "Q" i:max => Patch.recover (S.patch i) (comparisons hr) hx
  (dimension_succ hr) (atlas hr) (atlas (stable_succ hr))
local notation "core" => (V × ℂ) × Model S.size
local notation "germ" => System.FamilyGerm (P := domains hr) (j := j)

theorem genuine (hz : z ∈ ball 0 (r i)) : ∀ᶠ q in 𝓝 (x,z), (germ) (H i) (Q i) q :=
  S.family_germ (comparisons hr) hx (dimension_succ hr) (atlas hr)
    (atlas (stable_succ hr)) i (ball_subset_closedBall (ball_subset_ball (S.disk i).small_lt.le hz))

theorem through (hz : z ∈ ball 0 (r i)) : (H i) (x,z) = ((p i) z).point ≫ π₀ := by
  have h := ball_subset_ball (S.disk i).small_lt.le hz
  rw [param_point hr _ h]
  exact (S.patch i).family_at (comparisons hr) hx (dimension_succ hr) (atlas hr)
    (atlas (stable_succ hr)) (ball_subset_closedBall h)

theorem cross (hz : z ∈ ball 0 (r i)) (hv : v ∈ ball 0 (r k)) (he : (p i) z = (p k) v) :
    AnalyticAt ℂ ((Q k) ∘ (H i)) (x,z) ∧ ((Q k) ∘ (H i)) (x,z) = (x,v) ∧
    ∀ᶠ t in 𝓝 (x,z), (H k) (((Q k) ∘ (H i)) t) = (H i) t ∧
      (((Q k) ∘ (H i)) t).1 = t.1 :=
  (genuine hx S i hz).self_of_nhds.transition (genuine hx S k hv).self_of_nhds
    (by rw [through hx S i hz, through hx S k hv, he])

omit [Smooth ((domains hr).curve j x).prestable.projection] in
def sample (q : V × ℂ) : core := (q, weights S ((p i) q.2))

omit [Smooth ((domains hr).curve j x).prestable.projection] in
theorem sample_smooth {q : V × ℂ} (hq : q.2 ∈ ball 0 (r i)) :
    ContDiffAt ℝ ∞ (sample S i) q :=
  contDiffAt_id.prodMk ((weights_regular S i hq).comp q contDiffAt_snd)

end Surface.Variation
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
