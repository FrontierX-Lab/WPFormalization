import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPFlowMarked

/-! Isolating the ends and a specified ordinary point makes all nearby weights constant. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter Metric Set
open scoped Manifold ContDiff Topology

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
namespace Surface.Variation

open ComplexEtale ComplexEtale.Forget ComplexEtale.Forget.Fibre
open WP.Geometry.Prestable IsManifold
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

local notation "s₀" => sample S i
local notation "u₀" => Travels hx S Finset.univ

local notation "Z" y:max => Pieces.curve (domains hr) j y
local notation "Y₁" y:max => Surface hr (Z y)
local notation "A" y:max => above (hr := hr) (j := j) (x := y)

theorem isolated_quiet {M : Set (Point (Y).prestable.curve)}
    (hi : S.Isolates M) {u : X} (hu : u.point ∈ M) : Quiet S u := by
  obtain ⟨l,w,hw,rfl⟩ := cover S u
  have ht := ball_subset_ball (S.disk l).small_lt.le hw
  rw [param_point hr _ ht] at hu
  obtain rfl := hi l w (ball_subset_closedBall ht) hu
  have he : ∀ᶠ w in 𝓝 (0 : ℂ), ∀ k, k ≠ l → weights S ((p l) w) k = 0 := by
    apply eventually_all.mpr
    intro k
    by_cases h : k = l
    · exact Eventually.of_forall fun _ hk => (hk h).elim
    rcases weights_visit S l k hw with hv | ⟨v,hv,he⟩
    · exact hv.mono fun _ h' _ => h'
    have hh := congrArg Surface.point he.symm
    have ht' := ball_subset_ball (S.disk k).small_lt.le hv
    rw [param_point hr _ ht',param_point hr _ ht] at hh
    obtain rfl := hi k v (ball_subset_closedBall ht') (hh.symm ▸ hu)
    exact (h (S.distinct hh)).elim
  have h : ∀ᶠ w in 𝓝 (0 : ℂ), weights S ((p l) w) = weights S ((p l) 0) := by
    filter_upwards [he] with w h'
    ext1 k
    by_cases hk : k = l
    · subst k
      have hv : weights S ((p l) w) l = 1 := by
        have h₁ := weights_sum S ((p l) w)
        rwa [Finset.sum_eq_single_of_mem l (Finset.mem_univ _)
          (fun j _ h => h' j h)] at h₁
      have hv' := weights_sum S ((p l) 0)
      rw [Finset.sum_eq_single_of_mem l (Finset.mem_univ _)
        (fun j _ h => he.self_of_nhds j h)] at hv'
      exact hv.trans hv'.symm
    exact (h' k hk).trans (he.self_of_nhds k hk).symm
  obtain ⟨ha,hb⟩ := local_read S l hw
  filter_upwards [hb,ha.eventually h] with y hy h'
  exact (congrArg (weights S) hy.symm).trans h'

theorem protective (u : X) : ∃ S' : System (Drop.forget hr) Y,
    Quiet S' u ∧ ∀ l : Fin n, Quiet S' (Surface.marked hr l) := by
  let M := insert u.point (Set.range (Y).prestable.marks)
  obtain ⟨S',hS⟩ := System.exists_isolating hr (Drop.forget hr) Y (dimension_succ hr)
    (atlas hr) (atlas (stable_succ hr)) (M := M)
    ((Set.finite_range _).insert _)
  exact ⟨S',isolated_quiet S' hS (Set.mem_insert _ _),
    fun l => isolated_quiet S' hS (Set.mem_insert_of_mem _ ⟨l,rfl⟩)⟩

end Surface.Variation
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
