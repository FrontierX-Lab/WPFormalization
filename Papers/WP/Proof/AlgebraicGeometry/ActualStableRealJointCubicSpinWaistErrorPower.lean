import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicSpinWaistErrorRate

/-! Uniform arbitrary-order estimates on parallel periods of the actual waist. -/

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

local notation "Jv" v:max => SmoothCurves.rotation d₀ v

open Set

open scoped Real
local notation "τ" => (2 * (π : ℂ) * Complex.I)

open Metric

theorem waist_error_power (hK : ActualReflection hr₁ K.J) (hN : GoodPotential hr₁ K.N)
    (i : J₀) (N : ℕ) {η κ r C B R : ℝ}
    (hη : 0 < η) (hκ : 0 < κ) (hr' : 0 < r) (hC : 0 < C) (hB : 0 ≤ B) (hR : 0 < R) :
    ∃ δ F : ℝ, 0 < δ ∧ 0 < F ∧
      ∀ (y : V) [Smooth ((domains hr₁).curve i
        (complexify d₀ y)).prestable.projection] (f : MarkedFlow hr₁ i y),
        MarkedFlow.Control hr₁ i f → ∀ {d : W} {A T : SL(2, ℝ)},
          let L := physicalLength ((f.f y).val.hom d)
          NormalizesImageAxis (f.f y).val d A →
          (∀ c : W, ∀ k : ℕ, 2 ≤ k → c ^ k ≠ d) → L < 1 / 4 →
          (∀ z : ℍ, f.U y (f.F.symm (diskLift f.b.toSL2R (diskRead T z))) = A • z) →
          (∀ z : ℍ, diskRead T (Axial.diagonal L • z) = f.deck d (diskRead T z)) →
          (∀ v, fderiv ℝ (K.moment i) y v =
            L * (∫ s in (0 : ℝ)..L, 2 * (f.waistLogQ T v s).re)) →
          ∀ (D : ℝ) (G : ℂ → ℂ) (k : ℤ) (e : ℂ),
            L < δ → 0 ≤ D → D / 2 * Real.exp (8 * κ / L) < 2 * r → ‖e‖ ≤ B * D →
            (k = 1 ∨ k = -1) → DifferentiableOn ℂ G (ball 0 (2 * (η / 4))) →
            (∀ (m : ℕ) (a : ℝ), L < a → (2 * (m : ℝ) + 1) * a ≤ η / 4 / 2 →
              ∀ w ∈ ball (0 : ℂ) (η / 4 / 2),
                L * ‖deriv G w - k * τ / L‖ ≤ 16 * C * π ^ 2 * (L / a) ^ m) →
            ∀ v : V, ∃ u ∈ Icc (-(1 / 16) : ℝ) (1 / 16),
              (∀ s ∈ Icc (0 : ℝ) L, waistShift u + s ∈ ball (0 : ℂ) R) ∧
              (fderiv ℝ (K.moment i) y v - 2 *
                (∫ s in (0 : ℝ)..L,
                  k * (τ + e) / deriv G (waistShift u + s) * f.waistLineQ T v u s).re) ^ 2 ≤
                F * L ^ N * K.N.metrics.curvature 0 i y ![v, Jv v] := by
  let R₀ := min R (η / 4 / 2)
  have hR₀ : 0 < R₀ := by unfold R₀; positivity
  obtain ⟨σ,hσ,hσ',hshift⟩ := waist_shift_radius (half_pos hR₀)
  obtain ⟨a₀,δ,F,_,hδ,hF,ha₀,hδ',hdecay⟩ := waist_error_rate N hη hκ hr' hC hB hσ
  refine ⟨min δ (R₀ / 2),F,lt_min hδ (half_pos hR₀),hF,?_⟩
  intro y hy f hc d A T L ha hp hs ht hd hm D G k e hsmall hD he hb hk hg hg' v
  have hL : 0 < L := ha.1
  obtain ⟨hl,hl'⟩ := lt_min_iff.mp hsmall
  obtain ⟨hE,hpower⟩ := hdecay L D e hL hl hD he hb
  obtain ⟨u,hu,hu'⟩ := K.waist_error_slice f hK hN hc ha hp hs ht hd hm v hσ hσ'
  have hw : ‖waistShift u‖ + L < R₀ := by linarith [hshift u hu]
  have hsub : R₀ ≤ η / 4 / 2 := min_le_right ..
  have hlog := hg' (N + 1) a₀ (hl.trans_le hδ') ha₀
  obtain ⟨hmem,hcont,hbound⟩ := waist_error_line hw
    (hg.mono (ball_subset_ball (hsub.trans (by linarith))))
    (fun z hz => hlog z (ball_subset_ball hsub hz))
  have hQ : 0 ≤ K.N.metrics.curvature 0 i y ![v, Jv v] := by
    apply le_trans _ (K.waist_quadratic_energy f hK hN hc ha hp hs ht v).2
    exact integral_nonneg fun _ => sq_nonneg _
  exact ⟨u,Icc_subset_Icc (neg_le_neg hσ') hσ' hu,
    fun s h => ball_subset_ball (min_le_left ..) (hmem s h),
    (hu' k e _ _ hk hE hcont hbound).trans (mul_le_mul_of_nonneg_right hpower hQ)⟩

end MeasuredCut
end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
