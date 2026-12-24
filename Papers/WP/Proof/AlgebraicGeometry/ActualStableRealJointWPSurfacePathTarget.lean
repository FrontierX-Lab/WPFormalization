import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSurfacePathCover
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSurfacePathMap

/-! All genuine total coordinates on a smooth fibre induce its analytic topology. -/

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

def above (u : X) : place := u.point ≫ π₀

omit [Smooth ((domains hr).curve j x).prestable.projection] in
theorem above_inj : Function.Injective (above (hr := hr) (j := j) (x := x)) := by
  intro u v huv
  apply Surface.ext
  apply pullback.hom_ext
  · exact huv
  · exact u.ground.trans v.ground.symm

omit [Smooth ((domains hr).curve j x).prestable.projection] in
theorem cross_map {B D : V × ℂ → place} {t f : place → V × ℂ}
    (h : (germ) B t (x, z)) (h' : (germ) D f (x, v)) (he : B (x, z) = D (x, v)) :
    map (fun w => B (x,w)) (𝓝 z) ≤ map (fun w => D (x,w)) (𝓝 v) := by
  obtain ⟨ha, ha', hg⟩ := h.transition h' he
  have ht := ha.continuousAt.tendsto
  rw [ha'] at ht
  have hw : Tendsto (fun w => (x,w)) (𝓝 z) (𝓝 (x, z)) :=
    continuousAt_const.tendsto.prodMk_nhds continuousAt_id.tendsto
  apply maps_le (continuousAt_snd.tendsto.comp (ht.comp hw))
  filter_upwards [hw.eventually hg] with w hq
  exact hq.1.symm.trans (congrArg D (Prod.ext hq.2 rfl))

theorem point_map (hz : z ∈ ball 0 (r i)) :
    map (fun w => (H i) (x,w)) (𝓝 z) =
      map (above (hr := hr) (j := j) (x := x)) (𝓝 ((p i) z)) := by
  have hp : map (p i) (𝓝 z) = 𝓝 ((p i) z) :=
    (diskChart hr Y (S.disk i)).symm.map_nhds_eq
      (ball_subset_ball (S.disk i).small_lt.le hz)
  rw [← hp, Filter.map_map]
  exact map_congr ((isOpen_ball.eventually_mem hz).mono fun _ hw => through hx S i hw)

include hx in
theorem homeomorphic {B : V × ℂ → place} {t : place → V × ℂ} (u : X)
    (h : (germ) B t (x, z)) (he : B (x, z) = above (hr := hr) (j := j) (x := x) u) :
    map (fun w => B (x,w)) (𝓝 z) = map above (𝓝 u) := by
  obtain ⟨T⟩ := Drop.disk_system hr Y
  obtain ⟨k,v,hv,rfl⟩ := cover T u
  have h' := (genuine hx T k hv).self_of_nhds
  rw [← point_map hx T k hv]
  have hf := he.trans (through hx T k hv).symm
  exact le_antisymm (cross_map h h' hf) (cross_map h' h hf.symm)

end Surface.Variation
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
