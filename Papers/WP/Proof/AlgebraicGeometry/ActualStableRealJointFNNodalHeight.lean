import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointFNDefining
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointFNNodalTrace

/-! One invariant defining function with lower product estimates throughout a finite cover. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff ENNReal

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale MeasureTheory WP.External.TopPairing WP.External
open OpenSmoothChartArrows WP.V5.GenuineChildCut Set

variable {g n : ℕ} (hr : 2 < 2 * g + n)

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Statements WP.V5.Local.Representation
open WP.V5.Local.Joint
namespace Physical

local notation "V" => RealModel (WP.dimension g n)

namespace Poincare

variable {d : ℕ}

open ComplexEtale.Crossing

open Pieces
local notation "Idx" => Index (families hr)
local notation "d₀" => WP.dimension g n

namespace Test

def total {I : Type} (w : Finset I) (T : I → Test hr) : Test hr where
  value i x := ∑ j ∈ w, (T j).value i x
  smooth i := ContDiffOn.sum fun j _ => (T j).smooth i
  invariant a x hx := Finset.sum_congr rfl fun j _ => (T j).invariant a x hx
  nonnegative i x hx := Finset.sum_nonneg fun j _ => (T j).nonnegative i x hx
  zero i x hx hn := Finset.sum_eq_zero fun j _ => (T j).zero i x hx hn

theorem total_lower {I : Type} (w : Finset I) (T : I → Test hr)
    {i : Idx} {x : V} (hx : x ∈ (charts hr).C.chart i) {j : I} (hj : j ∈ w)
    (h : Dominates (smoothOpen hr i) x ((T j).value i)) :
    Dominates (smoothOpen hr i) x ((total hr w T).value i) := by
  apply h.trans
  filter_upwards [((charts hr).C.chartOpen i).eventually_mem hx] with y hy
  exact Finset.single_le_sum (f := fun j => (T j).value i y)
    (fun j _ => (T j).nonnegative i y hy) hj

theorem compact_test (i : Idx) (K : Set V) (hk : IsCompact K)
    (hi : K ⊆ (charts hr).C.chart i) :
    ∃ T : Test hr, ∀ x ∈ K, Dominates (smoothOpen hr i) x (T.value i) := by
  choose T ht using fun x : K => local_test hr i x (hi x.property)
  let U := fun x : K => interior {y | Dominates (smoothOpen hr i) y ((T x).value i)}
  have hu : K ⊆ ⋃ x, U x := fun y hy => Set.mem_iUnion.mpr
    ⟨⟨y,hy⟩,mem_interior_iff_mem_nhds.mpr (ht ⟨y,hy⟩)⟩
  obtain ⟨w,hw⟩ := hk.elim_finite_subcover U (fun _ => isOpen_interior) hu
  refine ⟨total hr w T,fun x hx => ?_⟩
  obtain ⟨a,ha,ha'⟩ := Set.mem_iUnion₂.mp (hw hx)
  have h' : x ∈ {y | Dominates (smoothOpen hr i) y ((T a).value i)} := interior_subset ha'
  exact total_lower hr w T (hi hx) ha h'

variable {m : ℕ} (W : (domains hr).FiniteCover m)

def complete (T : Test hr) : Test hr where
  value i x := T.value i x + Defining.value hr W i x
  smooth i := (T.smooth i).add (Defining.smooth hr W i)
  invariant a x hx := congrArg₂ (· + ·) (T.invariant a x hx) (Defining.invariant hr W a x hx)
  nonnegative i x hx := by
    by_cases h : x ∈ smoothOpen hr i
    · exact add_nonneg (T.nonnegative i x hx) (Defining.positive hr W i h).le
    · rw [Defining.vanish hr W i hx h,add_zero]
      exact T.nonnegative i x hx
  zero i x hx hn := by rw [T.zero i x hx hn,Defining.vanish hr W i hx hn,add_zero]

def Positive (T : Test hr) : Prop := ∀ i x, x ∈ smoothOpen hr i → 0 < T.value i x

theorem exists_positive :
    ∃ T : Test hr, Positive hr T ∧ ∀ j, ∀ x ∈ (W.piece j).realSupport,
      Dominates (smoothOpen hr (W.piece j).target) x (T.value (W.piece j).target) := by
  choose T hT using fun j => compact_test hr (W.piece j).target _
    (W.piece j).compactReal (fun _ h => (W.piece j).inside h)
  let R := total hr Finset.univ T
  refine ⟨complete hr W R,fun i x h => add_pos_of_nonneg_of_pos
    (R.nonnegative i x h.1) (Defining.positive hr W i h),?_⟩
  intro j x hx
  let i := (W.piece j).target
  have hi : x ∈ (charts hr).C.chart i := (W.piece j).inside hx
  apply (total_lower hr Finset.univ T hi (Finset.mem_univ j) (hT j x hx)).trans
  filter_upwards [((charts hr).C.chartOpen i).eventually_mem hi] with y hy
  change R.value i y ≤ R.value i y + Defining.value hr W i y
  apply le_add_of_nonneg_right
  by_cases h : y ∈ smoothOpen hr i
  · exact (Defining.positive hr W i h).le
  · rw [Defining.vanish hr W i hy h]

def height (T : Test hr) (h : Positive hr T) : Height hr where
  value i := slow ∘ T.value i
  smooth i x hx := ((slow_smooth (h i x hx)).comp x
    ((T.smooth i).contDiffAt (((charts hr).C.chartOpen i).mem_nhds hx.1))).contDiffWithinAt
  invariant a x hx _ := congrArg slow (T.invariant a x hx)
  diverges i x hx hn t := by
    obtain ⟨ε,hε,h'⟩ := slow_large t
    have hc := (T.smooth i).continuousOn.continuousAt (((charts hr).C.chartOpen i).mem_nhds hx)
    have he : T.value i x < ε := by rw [T.zero i x hx hn]; exact hε
    filter_upwards [hc.eventually (gt_mem_nhds he)] with y hy hs
    exact h' _ (h i y hs) hy

end Test
end Poincare
end Physical

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
