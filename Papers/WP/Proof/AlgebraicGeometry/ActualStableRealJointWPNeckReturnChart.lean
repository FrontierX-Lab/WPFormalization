import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckReturnMark
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPThinBandRing
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckTurnPatch

/-! Plumbing charts realize a compact annulus in the uniformized surface. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter WP.Geometry.Cohomology
open scoped Topology ContDiff ENNReal

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale MeasureTheory WP.External.TopPairing WP.External
open OpenSmoothChartArrows WP.V5.GenuineChildCut Set
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Statements WP.V5.Local.Representation
open WP.V5.Local.Joint WPSource


namespace Surface

open WP.V5.Local.BorderedWP
open Physical.Holonomy.Goldman.Periods
open scoped UpperHalfPlane Manifold MatrixGroups
open WP.V5.Local.ConformalWitness.FilledComplex
open WP.V5.Local.ConformalWitness.CuspDiskFamily
open WP.Geometry.HyperbolicModel
open Physical.Holonomy.Goldman.Periods.Filling
open WP.Geometry.Prestable Pieces
namespace Realizable

variable {g n : ℕ} (h : 2 < 2 * g + n)
local notation "P₀" => actualWPPeripheral g n h
local notation "R₀" => actualWPReference g n h
local notation "V₀" => RealModel (WP.dimension g n)
local notation "Raw" => BorderedWP.MarkedRepresentation (P₀) 0
local notation "Class" => BorderedWP.MarkedClass (P₀) 0



open Drop.Thin ComplexEtale.Sheet Metric
attribute [local instance] PointedPrestableFamily.proper PointedPrestableFamily.lfp
  PointedPrestableFamily.flat Sheet.ModelAt.affine Sheet.ModelAt.immersion

local notation "k₀" => Spec (CommRingCat.of ℂ)
variable {T : Scheme.{0}} {F : StableMarkedCurveFamily T g n} {s : Point T}
    {R : StableMarkedCurveFamily (Spec (CommRingCat.of ℂ)) g n} [Smooth R.prestable.projection]
    {ρ : BorderedWP.MarkedRepresentation (actualWPPeripheral g n h) 0}
    (e : UniformizedBy h R ρ) {p : Point F.prestable.curve} (M : ModelAt F p)
    (H : Drop.Thin.Over R F s) {V : Set (Point M.W)} {r : ℝ}

local notation "Δ" => linearGroup (BorderedWP.markedImage ρ)
local notation "β" => Deck (Subtype.val R₀)

theorem annular_chart (D : Window M V) (hr : 0 < r) (hf : Filled M V r s) :
    let G := e.choose ∘ (band M H V false r h).value
    let A := ringSet r (M.pair.parameter s)
    (∀ z ∈ A, ContinuousAt G z) ∧ InjOn G A ∧
      ∀ z ∈ A, G z ∈ range (oldPoint Δ) ↔ z ≠ 0 := by
  intro G A
  let B := band M H V false r h
  have hh (w : ℂ) (hw : w ∈ A) : disk_read R B w ∧
      (w = 0 ↔ ∃ j, B.value w = marked h j) := by
    obtain ⟨h₁,h₂,h₃⟩ := ring_point M hr hw
    exact band_read M H D (fun _ => rfl) hf w h₁ h₂ h₃
  refine ⟨?_,?_,?_⟩
  · intro z hz
    have hm : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ B.value z :=
      interior_subset (read_regular R B (hh z hz).1)
    exact e.choose.continuous.continuousAt.comp hm.continuousAt
  · intro z hz w hw he
    exact (hh z hz).1.1.symm.trans ((congrArg B.read (e.choose.injective he)).trans
      (hh w hw).1.1)
  intro z hz
  refine (ordinary_iff ρ).trans ?_
  constructor
  · intro ho hn
    obtain ⟨j,hj⟩ := (hh z hz).2.mp hn
    exact ho j ((congrArg e.choose hj).trans (e.choose_spec j))
  intro hn j hj
  exact hn ((hh z hz).2.mpr ⟨j,e.choose.injective (hj.trans (e.choose_spec j).symm)⟩)

theorem annular_covers (D : Window M V) (z : ℍ)
    {v : Point M.W} (hv : inside M V r v)
    (he : v ≫ M.j = (oldChart h e z).point ≫ H.u) :
    oldPoint Δ (OrbitSurface.projection Δ z) ∈
      (e.choose ∘ (band M H V false r h).value) '' ringSet r (M.pair.parameter s) := by
  refine ⟨M.pair.X v,⟨mem_closedBall_zero_iff.mpr hv.2.1.le,?_⟩,?_⟩
  · have ht := (D.good _ hv.1).2.2.2.1
    rw [on_base M H he] at ht
    change ‖M.pair.parameter s‖ ≤ r * ‖M.pair.X v‖
    rw [← ht,norm_mul,mul_comm]
    exact mul_le_mul_of_nonneg_right hv.2.2.le (norm_nonneg _)
  have hm := (realize M H (b := false) (r := r) D (fun _ => rfl) hv.1 he).1
  exact (congrArg e.choose hm).trans (e.choose.apply_symm_apply _)

end Realizable

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
