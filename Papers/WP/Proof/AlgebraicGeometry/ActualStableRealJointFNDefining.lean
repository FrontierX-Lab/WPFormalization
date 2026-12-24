import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointFNPotential

/-! Smooth invariant functions defining the nodal locus, from genuine compact orbit traces. -/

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

open Pieces
local notation "Idx" => Index (families hr)
local notation "d₀" => WP.dimension g n


namespace Defining

/-- This multiplier is positive at exactly the smooth curves of a given chart. -/
theorem multiplier (i : Idx) :
    ∃ f : Model d₀ → ℝ, ContDiff ℝ ∞ f ∧ (∀ y, 0 ≤ f y) ∧
      ∀ y ∈ (domains hr i).coordinates.domain,
        (0 < f y ↔ Smooth ((domains hr).curve i y).prestable.projection) := by
  obtain ⟨a,h,hc,ha⟩ := (smooth_open hr i).exists_contDiff_support_eq (n := ⊤)
  have hb (x) : 0 ≤ a x := (ha (mem_range_self x)).1
  refine ⟨a ∘ (complexify d₀).symm,hc.comp (complexify d₀).symm.contDiff,
    fun _ => hb _,fun y hy => ?_⟩
  rw [Function.comp_apply,lt_iff_le_and_ne,and_iff_right (hb _),ne_comm,
    ← Function.mem_support,h]
  change complexify d₀ ((complexify d₀).symm y) ∈ (domains hr i).coordinates.domain ∧
    Smooth ((domains hr).curve i (complexify d₀ ((complexify d₀).symm y))).prestable.projection
    ↔ _
  rw [ContinuousLinearEquiv.apply_symm_apply,and_iff_right hy]

def scaled (u : Cutoff (domains hr)) : Cutoff (domains hr) :=
  let a := (multiplier hr u.target).choose
  { u with
    weight := fun y => u.weight y * a y
    smooth := u.smooth.mul (multiplier hr u.target).choose_spec.1
    nonneg := fun y => mul_nonneg (u.nonneg y) ((multiplier hr u.target).choose_spec.2.1 y)
    supported := fun y h => u.supported y (left_ne_zero_of_mul h) }

variable {m : ℕ} (W : (domains hr).FiniteCover m)

def value (i : Idx) (z : V) : ℝ :=
  ∑ k, mass (comparisons hr) (scaled hr (W.piece k)) i (complexify _ z)

theorem smooth (i : Idx) : ContDiffOn ℝ ∞ (value hr W i) ((charts hr).C.chart i) := by
  apply ContDiffOn.sum
  intro k _
  exact (mass_smooth (comparisons hr) (scaled hr (W.piece k)) i).comp
    (complexify d₀).contDiff.contDiffOn fun _ h => h

theorem invariant (a : (charts hr).A) (x : V) (hx : x ∈ (charts hr).C.overlap a) :
    value hr W ((charts hr).C.source a) x =
      value hr W ((charts hr).C.target a) ((charts hr).C.arrow a x) := by
  let y : (charts hr).C.chart ((charts hr).C.source a) := ⟨x,(charts hr).C.overlapSub a hx⟩
  let z : (charts hr).C.chart ((charts hr).C.target a) :=
    ⟨(charts hr).C.arrow a x,(charts hr).C.mapsTo a hx⟩
  obtain ⟨b⟩ := ((charts hr).comparison _ _ y z).mpr ⟨a,rfl,rfl,hx,rfl⟩
  exact Finset.sum_congr rfl fun _ _ =>
    mass_invariant (comparisons hr) _ y.2 z.2 b

theorem positive (i : Idx) {x : V} (h : x ∈ smoothOpen hr i) : 0 < value hr W i x := by
  obtain ⟨k,a,ha⟩ := W.covers i (complexify _ x) h.1
  refine Finset.sum_pos' ?_ ⟨k,Finset.mem_univ _,?_⟩
  · intro b _
    let v := scaled hr (W.piece b)
    let _ := fibre_finite (comparisons hr) h.1 v.compact v.inside
    let _ := Fintype.ofFinite (Fibre (comparisons hr) i v.target (complexify _ x) v.support)
    rw [mass,trace,finsum_eq_sum_of_fintype]
    exact Finset.sum_nonneg fun _ _ => v.nonneg _
  · let v := scaled hr (W.piece k)
    let _ := fibre_finite (comparisons hr) h.1 v.compact v.inside
    let _ := Fintype.ofFinite (Fibre (comparisons hr) i v.target (complexify _ x) v.support)
    rw [mass,trace,finsum_eq_sum_of_fintype]
    refine Finset.sum_pos' (fun _ _ => v.nonneg _) ⟨toFibre (comparisons hr) h.1 v.inside a,
      Finset.mem_univ _,?_⟩
    exact mul_pos ha (((multiplier hr v.target).choose_spec.2.2 a.1.val
      (v.inside a.1.property)).mpr (smooth_transfer a.2 h.2))

theorem vanish (i : Idx) {x : V} (hx : x ∈ (charts hr).C.chart i)
    (h : x ∉ smoothOpen hr i) : value hr W i x = 0 := by
  apply Finset.sum_eq_zero
  intro k _
  rw [mass_sheets (comparisons hr) _ hx]
  apply finsum_eq_zero_of_forall_eq_zero
  intro a
  let v := W.piece k
  have ha := (multiplier hr v.target).choose_spec.2
  have he : ¬0 < (multiplier hr v.target).choose a.1.val := fun he =>
    h ⟨hx,smooth_transfer (Groupoid.inv a.2) ((ha.2 _ (v.inside a.1.property)).mp he)⟩
  exact mul_eq_zero_of_right _ (le_antisymm (not_lt.mp he) (ha.1 _))

end Defining
end Physical

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
