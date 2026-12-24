import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSurfacePathMarked
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSurfacePathShift
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSurfacePathBridge

/-! Compose the successive marked displacements on all the disks. -/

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

variable (I : Finset (Fin S.size)) (a : Fin S.size → Model (WP.dimension g n) → ℂ)
local notation "F₀" => (V → X → place)

theorem advance_travels (hk : k ∉ I) (ha : AnalyticAt ℂ (a k) x)
    (G : F₀) (h : Travels hx S I G) :
    Travels hx S (insert k I) (advance hx S k I a G) := by
  intro i z hz
  obtain ⟨T,hT,ht,hg⟩ := h i z hz
  rcases weights_visit S i k hz with hv | ⟨v,hv,he⟩
  · refine ⟨T,hT,ht,?_⟩
    filter_upwards [hg,continuousAt_snd.eventually hv] with q hq hq'
    unfold advance
    rw [ite_eq_left hq',stage_skip x I _ hk hq']
    exact hq
  exact bridge hx S i k I a hk ha hz hv he G T hT ht hg

theorem walk (ha : ∀ i, AnalyticAt ℂ (a i) x) (h₀ : ∀ i, a i x = 0) :
    ∃ G : F₀, Travels hx S I G ∧ Marks hx S I a G := by
  induction I using Finset.induction_on with
  | empty => exact ⟨_, travel_empty hx S, marks_empty hx S a h₀⟩
  | @insert k I hk h =>
    obtain ⟨G,hG,hm⟩ := h
    exact ⟨_, advance_travels hx S k I a hk (ha k) G hG,
      advance_marks hx S k I a hk (ha k) (h₀ k) G hm⟩

omit [Smooth ((domains hr).curve j x).prestable.projection] in
theorem final_base (q : V × ℂ) : stage x Finset.univ (sample S i q) = q.1 := by
  simp [stage, sample, weights_sum]

end Surface.Variation
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
