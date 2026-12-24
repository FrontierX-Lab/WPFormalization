import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicSpinWaistStrip
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicSpinRegular

/-! The remaining covector on every physical cylinder, including at critical points. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open WP.Geometry.Cohomology
namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale Forget Pieces Forget.Descent WP.External.TopPairing
open Collision (stable_succ)
variable {g n : ℕ} (hr : 2 < 2 * g + n)

namespace Drop

open Physical OpenSmoothChartArrows MeasureTheory WP.External
local notation "d₀" => WP.dimension g (n + 1)
local notation "hr₁" => stable_succ hr
local notation "J₀" => Index (families hr₁)
local notation "V" => RealModel d₀
open Filter
open scoped _root_.Topology ContDiff
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Statements WP.V5.Local.Representation
open WP.V5.Local.Joint WPSource WP.V5.GenuineChildCut
open WP.V5.Local.BorderedSource WP.V5.BoundaryRelabelProposal
open Physical.Holonomy.Goldman.Periods Physical.SmoothCurves
open BorderedWP Origin Physical.Surgery Filter
open scoped _root_.Topology

local notation "P₁" => actualWPPeripheral g (n + 1) (stable_succ hr)
local notation "F₁" => actualWPStableFN g (n + 1) (stable_succ hr) 0 (fun _ => le_rfl)
open Physical.Boundary

namespace MeasuredCut

variable {hr} {t : Fin n} {a : ℝ} (K : MeasuredCut hr t a)

open _root_.AlgebraicGeometry Physical.Holonomy Physical.Holonomy.Goldman
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicBoundary
open scoped MatrixGroups Matrix.Norms.Elementwise
local notation "W" => Deck (Subtype.val (actualWPReference g (n + 1) hr₁))
local notation "SL₂" => SL(2, ℝ)

variable {i : Index (families (stable_succ hr))} {x : RealModel (WP.dimension g (n + 1))}
    [Smooth ((domains (stable_succ hr)).curve i
      (complexify (WP.dimension g (n + 1)) x)).prestable.projection]
    (flow : Surface.Path.MarkedFlow (stable_succ hr) i x)

open scoped UpperHalfPlane
open Surface.Path Physical.Holonomy.Goldman.Periods.Filling.Developing

theorem period_cost {L : ℝ} (hL : 0 < L) (f : ℝ → ℝ) (hf : Continuous f)
    (c : ℝ) (g : ℝ → ℝ) (hg : ContDiff ℝ 1 g) (he : g L = g 0) :
    (L * (∫ r in (0 : ℝ)..L, f r) + c) ^ 2 ≤
      L ^ 3 * ∫ r in (0 : ℝ)..L, (f r + c / L ^ 2 - deriv g r) ^ 2 := by
  have h := hg.continuous_deriv le_rfl
  have hc : Continuous (fun r => f r + c / L ^ 2) := hf.add continuous_const
  have H := waist_cauchy hL.le (fun r => f r + c / L ^ 2 - deriv g r) (hc.sub h)
  have hd : (∫ r in (0 : ℝ)..L, deriv g r) = 0 := by
    rw [intervalIntegral.integral_deriv_eq_sub (fun x _ => hg.differentiable one_ne_zero x)
      (h.intervalIntegrable _ _),he,sub_self]
  rw [intervalIntegral.integral_sub (hc.intervalIntegrable _ _) (h.intervalIntegrable _ _),
    hd,sub_zero,intervalIntegral.integral_add (hf.intervalIntegrable _ _)
      (continuous_const.intervalIntegrable _ _), intervalIntegral.integral_const,sub_zero,
    smul_eq_mul, neg_mul,neg_sq,mul_add,
    show L * (L * (c / L ^ 2)) = c by field_simp] at H
  exact H

theorem spin_gap_period (hc : MarkedFlow.Control hr₁ i flow) (hx : x ∈ K.strip i) :
    ∃ (d : W) (A T : SL₂),
      let L := physicalLength ((flow.f x).val.hom d)
      NormalizesImageAxis (flow.f x).val d A ∧ (∀ c : W, ∀ k : ℕ, 2 ≤ k → c ^ k ≠ d) ∧
      0 < L ∧ L < 1 / 4 ∧ K.moment i x = L ^ 2 / 2 ∧
      (∀ u : ℍ, flow.U x (flow.F.symm (diskLift flow.b.toSL2R (diskRead T u))) = A • u) ∧
      ∀ (Y v : V) (z : ℍ),
        let c := K.N.metrics.curvature 0 i x ![Y, v]
        let f := flow.waistSpeed hc A T v z
        K.spinGap i x Y v = L * (∫ r in (0 : ℝ)..L, f r) + c ∧
        ∀ g : ℝ → ℝ, ContDiff ℝ 1 g → g L = g 0 →
          K.spinGap i x Y v ^ 2 ≤
            L ^ 3 * ∫ r in (0 : ℝ)..L, (f r + c / L ^ 2 - deriv g r) ^ 2 := by
  obtain ⟨d,A,ha,hp,he⟩ := K.waist_primitive flow hx
  obtain ⟨T,ht,hd⟩ := flow.waist_matrix d A ha
  let L := physicalLength ((flow.f x).val.hom d)
  have hL : 0 < L := ha.1
  have hM : K.moment i x = L ^ 2 / 2 := he.self_of_nhds
  have hS : L < 1 / 4 := by
    have h₀ : turnRadius ≤ 1 / 2 := min_le_left _ _
    nlinarith [hx.2, K.small, turnRadius_pos]
  refine ⟨d,A,T,ha,hp,hL,hS,hM,ht,fun Y v z => ?_⟩
  have hz : waistLine T z L = flow.deck d (waistLine T z 0) := by
    have h₀ : Axial.diagonal 0 • z = z := by
      apply UpperHalfPlane.ext
      rw [Axial.diagonal_smul, UpperHalfPlane.coe_pos_real_smul, Complex.real_smul]
      simp
    rw [waistLine,waistLine,h₀]
    exact hd z
  have hl := ((flow.regular d).length
    (axial_of_frame _ A ha.1 ha.2)).differentiableAt one_ne_zero
  have hh (r : ℝ) : HasDerivAt (fun s : ℝ => s ^ 2 / 2) r r := by
    convert ((hasDerivAt_id' r).pow 2).div_const 2 using 1
    norm_num
  have hd' := ((hh _).comp_hasFDerivAt x hl.hasFDerivAt).fderiv
  simp only [Function.comp_def] at hd'
  have h : K.spinGap i x Y v =
      L * (∫ r in (0 : ℝ)..L, flow.waistSpeed hc A T v z r) +
        K.N.metrics.curvature 0 i x ![Y, v] := by
    unfold spinGap
    simp only [MarkedFlow.waistSpeed]
    rw [flow.length_period hc v d A ha (waist_line_smooth T z) (fun _ => diskRead_mem _ _) hz,
      he.fderiv_eq,hd']
    rfl
  exact ⟨h,fun g hg he' => by
    rw [h]
    exact period_cost hL _ (flow.waist_speed_continuous hc A T v z) _ g hg he'⟩

end MeasuredCut

end Drop

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
