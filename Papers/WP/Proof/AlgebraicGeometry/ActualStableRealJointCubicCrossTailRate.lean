import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicCrossTailScale

/-! In the reverse order of cuts the fixed angular error has a uniform linear rate. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter WP.Geometry.Cohomology
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale MeasureTheory WP.External.TopPairing WP.External
open OpenSmoothChartArrows WP.V5.GenuineChildCut Set
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Statements WP.V5.Local.Representation
open WP.V5.Local.Joint WPSource
open Physical Physical.SmoothCurves Physical.Holonomy Physical.Holonomy.Goldman
open Physical.Holonomy.Goldman.Periods
open Pieces Pieces.Moving.FibreIntegral Physical.Liouville BorderedWP Origin
open Drop Drop.Extension Drop.Genus Pieces.Moving
open WP.V5.Local.BorderedSource WP.V5.BoundaryRelabelProposal Physical.Surgery
open Physical.Boundary

open Collision (stable_succ)
open Surface Forget.Fibre Forget.Fibre.System Relative

namespace Drop.MeasuredCut

attribute [local instance] finiteType
open Sparse Sparse.Cubic.JointCap Physical.Weak Forget.Descent WP.External.TopPairing
variable {g n : ℕ} {hr : 2 < 2 * g + n} {t u : Fin n} {a b : ℝ}
local notation "h₁" => stable_succ hr
local notation "h₂" => stable_succ h₁
local notation "d₂" => WP.dimension g (n + 2)
local notation "V" => RealModel d₂
local notation "J₂" => Index (families h₂)
local notation "Y₂" => realDiagram (arrows h₁)
local notation "τ" => swapFresh n
local notation "S₀" => arrows h₁
local notation "V₀" => cover h₁
local notation "b₀" => Fin (Exists.choose (finite h₁))
local notation "i₀" b:max => Cutoff.target (FiniteCover.piece V₀ b)
local notation "J₀" => SmoothCurves.rotation d₂
variable (K : MeasuredCut (stable_succ hr) t.succ a) (L : MeasuredCut (stable_succ hr) u.succ b)
local notation "Ω₁" i:max y:max => K.N.metrics.curvature 0 i y
variable {i j : Index (families (stable_succ (stable_succ hr)))}
    {x : RealModel (WP.dimension g (n + 2))}

set_option maxHeartbeats 2700000 in
-- Keep the two physical derivatives, the fixed curvature and the cutoff weight in one chart.
theorem tail_local_rate (hK : ActualReflection h₂ K.J) (hN : GoodPotential h₂ K.N)
    (hL : ActualReflection h₂ L.J) (hM : GoodPotential h₂ L.N)
    (E : FixedClosed h₁) (hE : E.ChartBounded)
    (ε : ℝ) (l : b₀) (hx : x ∈ (Y₂).chart (i₀ l)) :
    ∃ (δ : ℝ) (B : V → ℝ), 0 < δ ∧ Integrable B ∧ (∀ y, 0 ≤ B y) ∧
      ∀ᶠ y in 𝓝 x, y ∈ interior h₁ (i₀ l) → y ∈ ((V₀).piece l).realSupport →
        ∀ s : ℝ, ∀ (hs : 0 < s) (hu : 3 * s ≤ b / 4), s < δ →
          let W := K.fixedOtherRise L hK hL τ hs hu
          ‖K.fixedFirstBend E W ε (s ^ 2) l y‖ ≤ s * B y := by
  obtain ⟨δ,C,D,F,hδ,hC,hD,hF,hv⟩ := K.tail_waist (hr := hr) L hK hN hL hM hx ε 12
  obtain ⟨R,hR,hA⟩ := hE l
  obtain ⟨U,hU,hT⟩ := fixed_collision_bounded (hr := h₁) t.succ ε l
  obtain ⟨B,hI,hP,hb⟩ := K.tail_bend_local (hr := hr) hN ε l
    (C := C * 9 ^ 6) (F := F * 9 ^ 6) (D := D * 9 ^ 6)
    (by positivity) (by positivity) hR hU hx
  obtain ⟨M,hM₀,hcost⟩ := tail_bend_cost d₂
  refine ⟨min 1 (δ / 3),fun y => M * B y,by positivity,hI.const_mul M,
    fun y => mul_nonneg hM₀ (hP y),?_⟩
  filter_upwards [hv,hb] with y hv' hb' hi ht s hs hu hs' W
  obtain ⟨hs₁,hsδ⟩ := lt_min_iff.mp hs'
  let i := i₀ l
  let q := K.otherMoment τ u.succ i y
  let r := K.moment i y
  let w := ((V₀).normalized S₀ l).realWeight y
  let T := -(localized h₁ t.succ ε).curvature.val i y
  let β := collisionAngular h₁ t.succ ε i y
  let ξ := fderiv ℝ (K.otherMoment τ u.succ i) y
  let G := fun k => w * fixedBend (Ω₁ i y) (E.form i y) T β ξ 2 k
  have hW : fderiv ℝ (W.value i) y = deriv (rise s) q • ξ :=
    K.fixed_other_rise_deriv L hK hL τ hs hu i hi
  have hzero : 0 ≤ s * (M * B y) := mul_nonneg hs.le (mul_nonneg hM₀ (hP y))
  change ‖deriv (rise (s ^ 2)) r * (w * fixedBend (Ω₁ i y) (E.form i y) T β
    (fderiv ℝ (W.value i) y) 2 0) - 2 * (rise (s ^ 2) r * (w * fixedBend (Ω₁ i y)
      (E.form i y) T β (fderiv ℝ (W.value i) y) 2 1))‖ ≤ s * (M * B y)
  rw [hW,fixed_bend_smul,fixed_bend_smul,mul_left_comm w,mul_left_comm w]
  change ‖deriv (rise (s ^ 2)) r * (deriv (rise s) q * G 0) -
    2 * (rise (s ^ 2) r * (deriv (rise s) q * G 1))‖ ≤ _
  by_cases hr' : r ≤ s ^ 2
  · rw [rise_left (pow_pos hs 2) hr',rise_first (pow_pos hs 2) hr',zero_mul,zero_mul,
      mul_zero,sub_zero,norm_zero]
    exact hzero
  by_cases hq : q ∈ Ioo (s / 2) (3 * s)
  · have hq₀ : 0 < q := (half_pos hs).trans hq.1
    have hqδ : q < δ := hq.2.trans (by linarith)
    obtain ⟨v,hβ,hv₁,hζ⟩ := hv' hi hqδ
    obtain ⟨h₆,h₃,h₂'⟩ := tail_bend_scale hs hs₁.le hq₀ hq.2.le
    have hξ (z : V) : ((ξ + capSlot (Ω₁ i y) v) z) ^ 2 ≤
        F * 9 ^ 6 * (s ^ 2) ^ 6 * (Ω₁ i y) ![z,J₀ z] := by
      have hnn : 0 ≤ (Ω₁ i y) ![z,J₀ z] := nonneg_of_mul_nonneg_right
        ((sq_nonneg _).trans (hζ z)) (by positivity : 0 < F * q ^ 12)
      refine (hζ z).trans (mul_le_mul_of_nonneg_right ?_ hnn)
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left h₆ hF.le
    have hβ' : ‖β ![v]‖ ≤ C * 9 ^ 6 * (s ^ 2) ^ 2 := by
      rw [mul_assoc]
      exact hβ.trans (mul_le_mul_of_nonneg_left h₂' hC.le)
    have hv₂ : ‖v‖ ≤ D * 9 ^ 6 * (s ^ 2) ^ 3 := by
      rw [mul_assoc]
      exact hv₁.trans (mul_le_mul_of_nonneg_left h₃ hD.le)
    have hres := hb' hi _ v ξ (pow_pos hs 2) (not_le.mp hr').le hβ' hv₂ hξ
      (E.form i y) T (hA _ ht hi) (hT _ ht hi) 2
    exact hcost s r q (B y) (G 0) (G 1) hs hs₁.le (hres 0) (hres 1)
  have hoff : deriv (rise s) q = 0 := by simpa using order_rise_off hs hq 0
  rw [hoff,zero_mul,zero_mul,mul_zero,mul_zero,mul_zero,sub_zero,norm_zero]
  exact hzero

end Drop.MeasuredCut
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
