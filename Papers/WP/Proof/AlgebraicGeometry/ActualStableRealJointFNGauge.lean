import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointFNIntegrable

/-! Cutting off an invariant primitive and extending by zero at the boundary. -/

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

theorem smooth_transfer {Y Z : Object g n} (b : Y ⟶ Z) (h : Smooth Y.prestable.projection) :
    Smooth Z.prestable.projection := by
  rw [← (Groupoid.inv b).hom_over]
  infer_instance

theorem smooth_arrow (a : (charts hr).A) {x : V} (hx : x ∈ (charts hr).C.overlap a) :
    x ∈ smoothOpen hr ((charts hr).C.source a) ↔
      (charts hr).C.arrow a x ∈ smoothOpen hr ((charts hr).C.target a) := by
  let y : (charts hr).C.chart ((charts hr).C.source a) := ⟨x,(charts hr).C.overlapSub a hx⟩
  let z : (charts hr).C.chart ((charts hr).C.target a) :=
    ⟨(charts hr).C.arrow a x,(charts hr).C.mapsTo a hx⟩
  obtain ⟨b⟩ := ((charts hr).comparison _ _ y z).mpr ⟨a,rfl,rfl,hx,rfl⟩
  exact ⟨fun h => ⟨z.2,smooth_transfer b h.2⟩,
    fun h => ⟨y.2,smooth_transfer (Groupoid.inv b) h.2⟩⟩

/-- An exhaustion height and a primitive on the smooth locus. -/
structure Gauge (hr : 2 < 2 * g + n) where
  height : Index (families hr) → V → ℝ
  form : Index (families hr) → V → Alt d₀ 1
  height_smooth : ∀ i, ContDiffOn ℝ ∞ (height i) (smoothOpen hr i)
  form_smooth : ∀ i, ContDiffOn ℝ ∞ (form i) (smoothOpen hr i)
  height_change : ∀ a x, x ∈ (charts hr).C.overlap a →
    x ∈ smoothOpen hr ((charts hr).C.source a) →
    height ((charts hr).C.source a) x =
      height ((charts hr).C.target a) ((charts hr).C.arrow a x)
  form_change : ∀ a x, x ∈ (charts hr).C.overlap a →
    x ∈ smoothOpen hr ((charts hr).C.source a) →
    form ((charts hr).C.source a) x =
      (form ((charts hr).C.target a) ((charts hr).C.arrow a x)).compContinuousLinearMap
        (fderiv ℝ ((charts hr).C.arrow a) x)
  diverges : ∀ i x, x ∈ (charts hr).C.chart i → x ∉ smoothOpen hr i →
    ∀ t : ℝ, ∀ᶠ z in 𝓝 x, z ∈ smoothOpen hr i → t ≤ height i z

namespace Gauge

variable {hr} (G : Gauge hr)

def weight (j : ℕ) (i : Idx) (x : V) : ℝ := Real.smoothTransition (j - G.height i x)

def value (j : ℕ) (i : Idx) : V → Alt d₀ 1 :=
  (smoothOpen hr i).indicator fun x => G.weight j i x • G.form i x

theorem value_near (j : ℕ) (i : Idx) {x : V} (hx : x ∈ smoothOpen hr i) :
    G.value j i =ᶠ[𝓝 x] fun z => G.weight j i z • G.form i z := by
  filter_upwards [(smooth_open hr i).eventually_mem hx] with z hz
  exact indicator_of_mem hz _

theorem value_boundary (j : ℕ) (i : Idx) {x : V}
    (hx : x ∈ (charts hr).C.chart i)
    (h : x ∉ smoothOpen hr i) : G.value j i =ᶠ[𝓝 x] 0 := by
  filter_upwards [G.diverges i x hx h j] with z hz
  by_cases h' : z ∈ smoothOpen hr i
  · rw [value,indicator_of_mem h',weight,
      Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr (hz h')),zero_smul]
    rfl
  exact indicator_of_notMem h' _

end Gauge

end Physical

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
