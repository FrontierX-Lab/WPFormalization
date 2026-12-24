import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckDiskShort
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckPlotConformal

/-! Normalization of an actual embedded analytic disk with exactly two marked points. -/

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

open Metric

open IsManifold Developing
open WP.V5.Local.ConformalWitness.CuspPuncturedDisk
open WP.V5.Local.WeilPetersson WP.Geometry.HyperbolicBoundary
open scoped Real
local notation "πi" => (Complex.ofReal Real.pi * Complex.I)
local notation "tw" => (2 * Complex.ofReal Real.pi * Complex.I)
local notation "SL₂" => SL(2, ℝ)

open Sphere
variable {g n : ℕ} (h : 2 < 2 * g + n)
local notation "P" => actualWPPeripheral g n h
local notation "R₀" => actualWPReference g n h
local notation "D₀" => Deck (Subtype.val R₀)
local notation "Fₙ" => actualWPStableFN g n h 0 (fun _ => le_rfl)
variable (ρ : BorderedWP.MarkedRepresentation (actualWPPeripheral g n h) 0)
local notation "Γ" => linearGroup (BorderedWP.markedImage ρ)
local notation "π₀" => OrbitSurface.projection Γ
local notation "op" => oldPoint (Γ) ∘ π₀
local notation "X" => CompleteSurface (BorderedWP.markedImage ρ)


local notation "i₀" => (Complex.ofReal (Real.pi / 2) * Complex.I)
local notation "m" => BorderedWP.markedImage ρ
local notation "G" z:max i:max => z * PeripheralSystem.generator P i * z⁻¹

local notation "k₀" => Spec (CommRingCat.of ℂ)

theorem plot_short {S : ℝ} (hs : 0 < S) (i j : Fin n)
    {C : StableMarkedCurveFamily k₀ g n} [Smooth C.prestable.projection]
    (e : UniformizedBy h C ρ) {r : ℝ} (p : ℂ → Point C.prestable.curve)
    (hp : ∀ z, p z ≫ C.prestable.projection = 𝟙 _) (hi : Set.InjOn p (ball (0 : ℂ) r))
    (a : ℂ) (hj : p 0 = C.prestable.marks j) (he : p a = C.prestable.marks i)
    (ha : 0 < ‖a‖) (hr : (Real.exp (S * Real.pi) + 2) * ‖a‖ < r)
    (hf : ∀ z ∈ ball (0 : ℂ) r, Brody.Plot p z ∧
      ∀ t, p z = C.prestable.marks t → t = j ∨ t = i) :
    ∃ u v : D₀, physicalLength (ρ.val.hom ((G v j) * (G u i))) ≤ 2 * Real.pi / S := by
  let q := a / 2
  let l := fun z : ℂ => q * z + q
  let E := Real.exp (S * Real.pi)
  have hn := norm_pos_iff.mp ha
  have hq : q ≠ 0 := div_ne_zero hn (by norm_num)
  have hE : 1 < E := Real.one_lt_exp_iff.mpr (mul_pos hs Real.pi_pos)
  have hl (z : ℂ) (hz : ‖z‖ < E) : l z ∈ ball (0 : ℂ) r := by
    rw [mem_ball,dist_zero_right]
    refine (norm_add_le _ _).trans_lt ?_
    rw [norm_mul,show q = a / 2 from rfl,norm_div,Complex.norm_ofNat]
    change (E + 2) * ‖a‖ < r at hr
    nlinarith [mul_lt_mul_of_pos_left hz ha,mul_pos ha (zero_lt_one.trans hE)]
  have h₁ : l 1 = a := by unfold l q;ring
  have h₂ : l (-1) = 0 := by unfold l;ring
  let f := fun z => e.choose ⟨p z,hp z⟩
  have hl' : Function.Injective l := fun _ _ h =>
    mul_left_cancel₀ hq (add_right_cancel h)
  apply disk_short h ρ hs i j (f ∘ l)
  · rw [Function.comp_apply,h₁,← e.choose_spec]
    exact congrArg e.choose (Surface.ext he)
  · rw [Function.comp_apply,h₂,← e.choose_spec]
    exact congrArg e.choose (Surface.ext hj)
  intro z hz
  have h₀ := hl z hz
  have hc := plot_conformal h e p hp hi (fun w hw => (hf w hw).1) _ h₀
  refine ⟨conformal_affine (w := z) (b := q) hq hc,fun h₃ h₄ => ?_⟩
  apply (ordinary_iff ρ).mpr
  intro t ht
  have hm : p (l z) = C.prestable.marks t :=
    congrArg Surface.point (e.choose.injective (ht.trans (e.choose_spec t).symm))
  rcases (hf _ h₀).2 t hm with rfl|rfl
  · apply h₄
    apply hl'
    exact hi h₀ (hl _ (by rw [norm_neg,norm_one];exact hE)) (by rw [h₂,hm,hj])
  apply h₃
  apply hl'
  exact hi h₀ (hl _ (by rw [norm_one];exact hE)) (by rw [h₁,hm,he])


end Realizable

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
