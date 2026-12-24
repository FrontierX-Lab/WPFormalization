import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSurfacePathWalk

/-! Displacements preserve every centred section on all intermediate fibres. -/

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

omit [Smooth ((domains hr).curve j x).prestable.projection] in
theorem other_vanish {l : Fin n} (hl : (S.disk i).point 0 = (Y).prestable.marks l)
    (h : k ≠ i) : ∀ᶠ w in 𝓝 (0 : ℂ), weights S ((p i) w) k = 0 := by
  have h₀ := mem_ball_self (x := (0 : ℂ)) (S.disk i).small.pos
  rcases weights_visit S i k h₀ with H₀ | ⟨v,hv,he⟩
  · exact H₀
  have he' := congrArg Surface.point he.symm
  have ht := ball_subset_ball (S.disk k).small_lt.le hv
  rw [param_point hr _ ht, param_point hr _ (mem_ball_self (S.disk i).pos)] at he'
  have hv₀ := (S.patch k).isolated v (ball_subset_closedBall ht) l (he'.trans hl)
  subst v
  exact (h (S.distinct he')).elim

theorem advance_marks (hk : k ∉ I) (ha : AnalyticAt ℂ (a k) x) (h₀ : a k x = 0)
    (G : F₀) (h : Marks hx S I a G) :
    Marks hx S (insert k I) a (advance hx S k I a G) := by
  intro i l hl
  by_cases he : k = i
  · subst i
    let B (q : V × ℂ) := (stage x I (sample S k q), a k (stage x I (sample S k q)) + q.2)
    have hb : stage x I (sample S k (x,0)) = x := stage_central _ _ _ _
    have hm := (sample_smooth S k (q := (x,0))
      (mem_ball_self (S.disk k).small.pos)).continuousAt
    have hd := (stage_analytic x I _).continuousAt.comp hm
    have hu := ha.continuousAt
    rw [← hb] at hu
    have ht : ContinuousAt B (x,0) :=
      hd.prodMk ((hu.comp (f := stage x I ∘ sample S k) hd).add continuousAt_snd)
    have hn := ht.tendsto
    rw [show B (x,0) = (x,0) by unfold B; rw [hb,h₀,zero_add]] at hn
    have hg := (genuine hx S k (mem_ball_self (S.disk k).small.pos)).self_of_nhds
    filter_upwards [h k l hl,hn.eventually hg.2.1] with q hq hq'
    unfold advance
    split
    · rename_i hh
      rw [stage_skip x I _ hk hh]
      exact hq
    rw [hq, show (Q k) ((H k) (B q)) = B q from hq']
    change (H k) (_, a k _ + q.2 + _ - _) = _
    congr 2
    abel
  filter_upwards [h i l hl,continuousAt_snd.eventually (other_vanish S i k hl he)]
    with q hq hq'
  unfold advance
  rw [ite_eq_left hq',stage_skip x I _ hk hq']
  exact hq

end Surface.Variation
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
