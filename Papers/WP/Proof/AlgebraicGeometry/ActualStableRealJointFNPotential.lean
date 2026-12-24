import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointFNControlledComparison

/-! Reference Chern potentials and invariant differences on the actual smooth locus. -/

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

def jump (L : Fin n → ℝ) :=
  (2 * Real.pi ^ 2) • lineGaugeJump (logarithmicLine hr) +
    ∑ i, (L i ^ 2 / 2) • lineGaugeJump ((charts hr).X.line i ((charts hr).frames i))

def reference (L : Fin n → ℝ) :
    LocalGaugePotential (charts hr).C (smoothSlice hr L).val (jump hr L) := by
  have h := (smoothCuspLaw hr).add (smoothSliceLaw hr L)
  rw [add_sub_cancel] at h
  exact h

structure Height (hr : 2 < 2 * g + n) where
  value : Index (families hr) → V → ℝ
  smooth : ∀ i, ContDiffOn ℝ ∞ (value i) (smoothOpen hr i)
  invariant : ∀ a x, x ∈ (charts hr).C.overlap a →
    x ∈ smoothOpen hr ((charts hr).C.source a) →
    value ((charts hr).C.source a) x =
      value ((charts hr).C.target a) ((charts hr).C.arrow a x)
  diverges : ∀ i x, x ∈ (charts hr).C.chart i → x ∉ smoothOpen hr i →
    ∀ t : ℝ, ∀ᶠ z in 𝓝 x, z ∈ smoothOpen hr i → t ≤ value i z

structure Potential (L : Fin n → ℝ) where
  form : Index (families hr) → V → Alt d₀ 1
  smooth : ∀ i, ContDiffOn ℝ ∞ (form i) (smoothOpen hr i)
  changeLocal : ∀ a x, x ∈ (charts hr).C.overlap a →
    x ∈ smoothOpen hr ((charts hr).C.source a) →
    form ((charts hr).C.source a) x =
      (form ((charts hr).C.target a) ((charts hr).C.arrow a x)).compContinuousLinearMap
        (fderiv ℝ ((charts hr).C.arrow a) x) + jump hr L a x

namespace Potential

variable {hr} {L : Fin n → ℝ} (U : Potential hr L)

def difference (i : Idx) : V → Alt d₀ 1 :=
  U.form i - (reference hr L).localForm i

def gauge (H : Height hr) : Gauge hr where
  height := H.value
  form := U.difference
  height_smooth := H.smooth
  form_smooth i := (U.smooth i).sub ((reference hr L).smooth i |>.mono (fun _ h => h.1))
  height_change := H.invariant
  form_change a x hx hs := by
    rw [difference,Pi.sub_apply,U.changeLocal a x hx hs,(reference hr L).changeLocal a x hx,
      add_sub_add_right_eq_sub,difference,Pi.sub_apply]
    exact (map_sub (ContinuousAlternatingMap.compContinuousLinearMapCLM
      (fderiv ℝ ((charts hr).C.arrow a) x)) _ _).symm
  diverges := H.diverges

theorem derivative (i : Idx) {x : V} (h : x ∈ smoothOpen hr i) :
    extDeriv (U.difference i) x = extDeriv (U.form i) x - (smoothSlice hr L).val.val i x := by
  have h₁ := ((U.smooth i).contDiffAt
    ((smooth_open hr i).mem_nhds h)).differentiableAt (by simp)
  have h₂ := (((reference hr L).smooth i).contDiffAt
    (((charts hr).C.chartOpen i).mem_nhds h.1)).differentiableAt (by simp)
  rw [difference,← (reference hr L).derivative i x h.1]
  simp only [extDeriv, fderiv_sub h₁ h₂,
    ← ContinuousAlternatingMap.alternatizeUncurryFinCLM_apply, map_sub]

theorem limit_eq (H : Height hr) (i : Idx) {x : V} (h : x ∈ smoothOpen hr i) :
    (U.gauge H).limit L i x = extDeriv (U.form i) x := by
  rw [Gauge.limit, indicator_of_mem h]
  change _ + extDeriv (U.difference i) x = _
  rw [U.derivative i h]
  abel

end Potential

end Physical

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
