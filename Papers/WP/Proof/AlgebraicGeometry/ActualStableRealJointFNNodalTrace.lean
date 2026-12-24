import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointFNNodalWeight

/-! An invariant second-order test function from one compactly supported piece. -/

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

structure Test where
  value : Idx → V → ℝ
  smooth : ∀ i, ContDiffOn ℝ ∞ (value i) ((charts hr).C.chart i)
  invariant : ∀ (a : (charts hr).A) (x : V), x ∈ (charts hr).C.overlap a →
    value ((charts hr).C.source a) x = value ((charts hr).C.target a) ((charts hr).C.arrow a x)
  nonnegative : ∀ i x, x ∈ (charts hr).C.chart i → 0 ≤ value i x
  zero : ∀ i x, x ∈ (charts hr).C.chart i → x ∉ smoothOpen hr i → value i x = 0

def traceWeight (v : Cutoff (domains hr))
    (h : ∀ z, z ∉ smoothOpen hr v.target → v.weight (complexify _ z) = 0) : Test hr where
  value i x := mass (comparisons hr) v i (complexify _ x)
  smooth i := (mass_smooth (comparisons hr) v i).comp (complexify d₀).contDiff.contDiffOn
    fun _ h => h
  invariant a x hx := by
    let y : (charts hr).C.chart ((charts hr).C.source a) := ⟨x,(charts hr).C.overlapSub a hx⟩
    let z : (charts hr).C.chart ((charts hr).C.target a) :=
      ⟨(charts hr).C.arrow a x,(charts hr).C.mapsTo a hx⟩
    obtain ⟨b⟩ := ((charts hr).comparison _ _ y z).mpr ⟨a,rfl,rfl,hx,rfl⟩
    exact mass_invariant (comparisons hr) _ y.2 z.2 b
  nonnegative i x hx := by
    let _ := fibre_finite (comparisons hr) hx v.compact v.inside
    let _ := Fintype.ofFinite (Fibre (comparisons hr) i v.target (complexify _ x) v.support)
    rw [mass,trace,finsum_eq_sum_of_fintype]
    exact Finset.sum_nonneg fun _ _ => v.nonneg _
  zero i x hx hn := by
    rw [mass_sheets (comparisons hr) _ hx]
    apply finsum_eq_zero_of_forall_eq_zero
    intro a
    let y := (complexify d₀).symm a.1.val
    have he : complexify d₀ y = a.1.val := ContinuousLinearEquiv.apply_symm_apply _ _
    rw [← he]
    apply h
    intro hy
    have hs := hy.2
    rw [he] at hs
    exact hn ⟨hx,smooth_transfer (Groupoid.inv a.2) hs⟩

theorem trace_lower (v : Cutoff (domains hr))
    (h : ∀ z, z ∉ smoothOpen hr v.target → v.weight (complexify _ z) = 0)
    (x : V) (hx : x ∈ (charts hr).C.chart v.target) :
    v.weight (complexify _ x) ≤ (traceWeight hr v h).value v.target x := by
  by_cases he : v.weight (complexify _ x) = 0
  · rw [he]
    exact (traceWeight hr v h).nonnegative _ _ hx
  change _ ≤ mass (comparisons hr) v _ _
  let _ := fibre_finite (comparisons hr) hx v.compact v.inside
  let _ := Fintype.ofFinite (Fibre (comparisons hr) v.target v.target (complexify _ x) v.support)
  rw [mass,trace,finsum_eq_sum_of_fintype]
  let a : (domains hr).Sheets v.target v.target (complexify _ x) v.support :=
    ⟨⟨_,v.supported _ he⟩,𝟙 _⟩
  let b := toFibre (comparisons hr) hx v.inside a
  exact Finset.single_le_sum (f := fun u => v.weight u.val.1)
    (fun _ _ => v.nonneg _) (Finset.mem_univ b)

theorem local_test (i : Idx) (p : V) (hp : p ∈ (charts hr).C.chart i) :
    ∃ T : Test hr, ∀ᶠ y in 𝓝 p, Dominates (smoothOpen hr i) y (T.value i) := by
  obtain ⟨f,hf,hk,hd,hn,h₀,h⟩ := local_weight hr i p hp
  let v : Cutoff (domains hr) := {
    target := i
    support := (complexify d₀) '' tsupport f
    compact := hk.image (complexify d₀).continuous
    inside := by rintro _ ⟨x,hx,rfl⟩; exact hf hx
    weight := f ∘ (complexify d₀).symm
    smooth := hd.comp (complexify d₀).symm.contDiff
    nonneg := fun _ => hn _
    supported := fun y hy => ⟨_,subset_tsupport f hy,ContinuousLinearEquiv.apply_symm_apply _ _⟩ }
  have hv (y : V) : v.weight (complexify d₀ y) = f y := by
    change f ((complexify d₀).symm (complexify d₀ y)) = _
    rw [ContinuousLinearEquiv.symm_apply_apply]
  have hz : ∀ z, z ∉ smoothOpen hr v.target → v.weight (complexify _ z) = 0 :=
    fun z h => (hv z).trans (h₀ z h)
  refine ⟨traceWeight hr v hz,?_⟩
  filter_upwards [h,((charts hr).C.chartOpen i).eventually_mem hp] with x hx hxi
  apply hx.trans
  filter_upwards [((charts hr).C.chartOpen i).eventually_mem hxi] with y hy
  rw [← hv y]
  exact trace_lower hr v hz _ hy

end Poincare
end Physical

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
