import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicWaistNodalRotation
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicWaistSpeedReal
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicSpinWaistErrorPower
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicSpinRegular

/-! Uniform estimates for the same vertical field in the angular and waist comparisons. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter Function Set
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open WP.Geometry.Prestable WP.Geometry.Cohomology ComplexEtale Forget Forget.Fibre Pieces
open Collision (stable_succ)
open Surface Realizable
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicBoundary
open WP.Analysis.PlanarRegularity WP.Analysis.PlanarRegularity.Beltrami
open WP.V5.Local.ConformalWitness.FilledComplex

namespace Drop.MeasuredCut

variable {g n : ℕ} (hr : 2 < 2 * g + n) (i : Index (families (stable_succ hr)))
local notation "F" => forget hr
local notation "Q" => source hr
local notation "P₀" => domains hr
local notation "V" => Model (WP.dimension g (n + 1))
local notation "W" => Model (WP.dimension g n)
local notation "R₀" => complexify (WP.dimension g (n + 1))
local notation "idx" => Projection.onIndex F i
local notation "m₀" => Projection.onChart F i
local notation "U₀" => LocalChart.domain (FramedChart.coordinates (Q i))
local notation "A" => Pieces.curve P₀ idx
local notation "G₀" => StableMarkedFamilyOver.family (Pieces.family P₀ idx)
local notation "T" => PointedPrestableFamily.curve (StableMarkedCurveFamily.prestable G₀)
local notation "o₀" y:max => LocalChart.point (FramedChart.coordinates (P₀ idx)) y
local notation "π₀" => PointedPrestableFamily.projection (StableMarkedCurveFamily.prestable G₀)
local notation "mk₀" => PointedPrestableFamily.marks (StableMarkedCurveFamily.prestable G₀)
local notation "p₀" => Genus.spinPosition hr (i := i)
local notation "H₀" => System.FamilyGerm (P := domains hr) (j := idx)

variable {H : Model (WP.dimension g n) × ℂ →
      Point ((domains hr).family ((forget hr).onIndex i)).family.prestable.curve}
    {c : Point ((domains hr).family ((forget hr).onIndex i)).family.prestable.curve →
      Model (WP.dimension g n) × ℂ}

local notation "V₀" => RealModel (WP.dimension g (n + 1))

open Physical OpenSmoothChartArrows WP.External Weak Physical.Boundary
local notation "Y₀" => realDiagram (arrows hr)
local notation "τ" => (2 * (Real.pi : ℂ) * Complex.I)
variable {hr} {t : Fin n} {a : ℝ} (K : MeasuredCut hr t a)

set_option maxHeartbeats 1800000 in
-- Control the common local chart, vertical derivative and two curvature contractions together.
include K in
theorem waist_spin_weights (ε : ℝ) (N : ℕ) {κ r : ℝ} (hκ : 0 < κ) (hr' : 0 < r)
    {b : V₀} (hb : b ∈ (Y₀).chart i) (hz : (sectionAt hr t).coord i b = 0)
    (hc : H₀ H c (m₀ ((R₀) b), 0))
    (ht : H (m₀ ((R₀) b), 0) = (o₀(m₀ ((R₀) b))) ≫ (mk₀) t) :
    ∃ (Y : V₀ → V₀) (L : V → ℂ) (B C : ℝ), AnalyticAt ℂ L ((R₀) b) ∧
      0 < B ∧ 0 < C ∧ ∀ᶠ y in 𝓝 b, y ∈ interior hr i →
        let v := Y y
        let z := (R₀) y
        let Δ := Genus.spinGap hr i t c z
        let β := collisionAngular hr t ε i y
        let E := -(localized hr t ε).curvature.val i y
        fderiv ℝ ((F).chartMap i) y v = 0 ∧
        fderiv ℝ ((sectionAt hr t).coord i) y v = spinRate ((sectionAt hr t).coord i y) ∧
        fderiv ℂ (m₀) z ((R₀) v) = 0 ∧
        (fderiv ℂ (c ∘ (p₀)) z ((R₀) v)).2 = Δ * (τ + Δ * L z) ∧
        Δ ≠ 0 ∧ ‖Δ * L z‖ ≤ B * ‖Δ‖ ∧
        (∀ u : V₀, ‖Δ‖ * ‖β ![u]‖ ≤ B * ‖u‖) ∧
        (∀ u : V₀, ‖β ![u]‖ * ‖capSlot E v‖ ≤ B ^ 2 * ‖u‖) ∧
        ∀ ℓ : ℝ, 0 < ℓ → ‖Δ‖ / 2 * Real.exp (8 * κ / ℓ) < 2 * r →
          ‖v‖ ≤ C * ℓ ^ N ∧ ‖β ![v] - 1‖ ≤ C * ℓ ^ N ∧ ‖capSlot E v‖ ≤ C * ℓ ^ N := by
  have hx : (R₀) b ∈ U₀ := hb
  have hz' : (sectionAt hr t).coord i ((R₀).symm ((R₀) b)) = 0 := by simpa using hz
  obtain ⟨Y,D,_,hD,hv⟩ := rotation_uniform_all i K hb hz ε
  obtain ⟨U,hU,hn,hunit⟩ := Genus.spin_gap_unit hr i hx t hz' hc ht
  obtain ⟨L,_,hL,_,hrate⟩ := Genus.spin_gap_real hr i hx t hz hc ht
  let S := (localized hr t ε).curvature.val i
  let bnd := fun y => max ‖L ((R₀) y)‖ (max (‖U ((R₀) y)‖ * K.poleCost i ε y)
    (max (D * ‖(U ((R₀) y))⁻¹‖) (‖S y‖ * (D * ‖(U ((R₀) y))⁻¹‖))))
  have hu : ContinuousAt (U ∘ ⇑(R₀)) b := hU.continuousAt.comp (R₀).continuous.continuousAt
  have hi := hu.inv₀ hn
  have hl : ContinuousAt (L ∘ ⇑(R₀)) b := hL.continuousAt.comp (R₀).continuous.continuousAt
  have hS : ContinuousAt S b := ((localized hr t ε).curvature.property.1 i).continuousOn
    |>.continuousAt (((Y₀).chartOpen i).mem_nhds hb)
  have hcont : ContinuousAt bnd b :=
    hl.norm.max ((hu.norm.mul (K.pole_cost_continuous ε i hb)).max
      ((hi.norm.const_mul D).max (hS.norm.mul (hi.norm.const_mul D))))
  let B := |bnd b| + 1
  have hB : 0 < B := by unfold B; positivity
  let C := B * (4 * r * N.factorial / (8 * κ) ^ N)
  have hC : 0 < C := by unfold C; positivity
  have h₀ : bnd b < B := (le_abs_self _).trans_lt (lt_add_one _)
  refine ⟨realRotation hr i t Y,L,B,C,hL,hB,hC,?_⟩
  filter_upwards [hv,hrate,(R₀).continuous.continuousAt.eventually hunit,
    hu.eventually_ne hn,hcont.eventually (gt_mem_nhds h₀)] with y hv' hq hmu hne hB'
  intro hy v z Δ β E
  obtain ⟨hs₁,hs₂,hs₃,hs₄⟩ := hv'
  obtain ⟨hzero,hspeed,_⟩ := hq v hs₁ hs₂
  obtain ⟨hBL,hB₁⟩ := max_lt_iff.mp hB'
  obtain ⟨hBU,hB₂⟩ := max_lt_iff.mp hB₁
  obtain ⟨hBD,hBS⟩ := max_lt_iff.mp hB₂
  let w := (sectionAt hr t).coord i y
  have hw : w ≠ 0 := section_nonzero hr t i hy.1 hy.2.2
  have he : Δ = w * U z := hmu
  change U z ≠ 0 at hne
  have hd : Δ ≠ 0 := ne_of_eq_of_ne he (mul_ne_zero hw hne)
  have hw' : ‖w‖ = ‖(U z)⁻¹‖ * ‖Δ‖ := by
    rw [he,← norm_mul,mul_comm w,inv_mul_cancel_left₀ hne]
  have hh : D * ‖w‖ ≤ B * ‖Δ‖ := by
    rw [hw',← mul_assoc]
    exact mul_le_mul_of_nonneg_right hBD.le (norm_nonneg _)
  have hcap : ‖capSlot E v‖ ≤ B * ‖Δ‖ := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro u
    have hE := (-S y).le_opNorm ![v,u]
    simp only [Fin.prod_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one,norm_neg] at hE
    rw [cap_slot_apply]
    refine hE.trans ?_
    calc
      _ ≤ ‖S y‖ * (D * ‖w‖ * ‖u‖) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hs₃ (norm_nonneg _)) (norm_nonneg _)
      _ = ‖S y‖ * (D * ‖(U z)⁻¹‖) * ‖Δ‖ * ‖u‖ := by rw [hw']; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hBS.le (norm_nonneg _)) (norm_nonneg _)
  have hp (u : V₀) : ‖Δ‖ * ‖β ![u]‖ ≤ B * ‖u‖ := by
    rw [he,norm_mul,mul_comm ‖w‖,mul_assoc]
    refine (mul_le_mul_of_nonneg_left (K.pole_cost ε i hy u) (norm_nonneg _)).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hBU.le (norm_nonneg _)
  refine ⟨hs₁,hs₂,hzero,?_,hd,?_,hp,?_,?_⟩
  · exact hspeed.trans (by change spinRate Δ + Δ ^ 2 * L z = _; rw [spinRate]; ring)
  · rw [norm_mul,mul_comm]
    exact mul_le_mul_of_nonneg_right hBL.le (norm_nonneg _)
  · intro u
    calc
      _ ≤ ‖β ![u]‖ * (B * ‖Δ‖) := mul_le_mul_of_nonneg_left hcap (norm_nonneg _)
      _ = B * (‖Δ‖ * ‖β ![u]‖) := by ring
      _ ≤ B * (B * ‖u‖) := mul_le_mul_of_nonneg_left (hp u) hB.le
      _ = B ^ 2 * ‖u‖ := by ring
  intro ℓ hℓ hg
  have hd' : B * ‖Δ‖ ≤ C * ℓ ^ N := by
    unfold C
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (Surface.Path.waist_gap_power N hκ hℓ
      (norm_nonneg Δ) hg) hB.le
  exact ⟨hs₃.trans (hh.trans hd'),(hs₄ hw).trans (hh.trans hd'),hcap.trans hd'⟩

end Drop.MeasuredCut
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
