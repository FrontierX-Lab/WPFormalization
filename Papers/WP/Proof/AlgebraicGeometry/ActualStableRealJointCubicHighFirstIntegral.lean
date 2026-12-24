import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicHighFirstHeight

/-! Split the finite-height Stokes integral and remove the cutoff at fixed positive scales. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open WP.Geometry.Cohomology Filter MeasureTheory
open scoped _root_.Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale Forget Pieces Forget.Descent WP.External.TopPairing
open Collision (stable_succ)
variable {g n : ℕ} (hr : 2 < 2 * g + n)

namespace Drop

attribute [local instance] finiteType
local notation "S₀" => arrows hr
local notation "Y₀" => realDiagram S₀
local notation "V₀" => cover hr
local notation "d₀" => WP.dimension g (n + 1)
local notation "hr₁" => stable_succ hr
local notation "J₀" => Index (families hr₁)
local notation "W₁" => FiniteCover.tracePartition S₀ V₀
local notation "V" => RealModel d₀
local notation "b₀" => Fin (Exists.choose (finite hr))
local notation "i₀" b:max => Cutoff.target (FiniteCover.piece V₀ b)

open Physical OpenSmoothChartArrows WP.External Weak Physical.Boundary

namespace MeasuredCut

variable {hr} {t : Fin n} {a : ℝ} (K : MeasuredCut hr t a) (G : CrossWeight hr)

local notation "W₂" => heightWeight (hr := hr)

private theorem integral_high_balance {α : Type*} [MeasureSpace α]
    {r : ℝ} {F B C U D : α → ℝ} (hf : Integrable F) (hb : Integrable B) (hc : Integrable C)
    (hu : Integrable U) (he : ∀ y, U y + D y = F y + r * C y - B y) :
    Integrable D ∧ (∫ y, U y) + (∫ y, D y) =
      (∫ y, F y) + r * (∫ y, C y) - (∫ y, B y) := by
  have hi : Integrable (fun y => F y + r * C y) := hf.add (hc.const_mul r)
  have hd : Integrable D := by
    apply ((hi.sub hb).sub hu).congr
    filter_upwards with y
    dsimp only [Pi.sub_apply]
    rw [← he, add_sub_cancel_left]
  refine ⟨hd, ?_⟩
  rw [← integral_add hu hd, ← integral_const_mul, ← integral_add hf (hc.const_mul r),
    ← integral_sub hi hb]
  exact integral_congr_ae (Eventually.of_forall he)

theorem high_flux_integral (H : Height hr₁) (hN : GoodPotential hr₁ K.N)
    (hb : K.HeightBound H) {p : ℕ} (hd : p < d₀) (ε : ℝ) {s : ℝ}
    (hs : 0 < s) (hu : 3 * s ≤ a / 4) :
    ∀ᶠ R in atTop, (∀ l, Integrable fun y => (W₂) H R (i₀ l) y * K.highBend G p ε s l y) ∧
      K.highBandIntegral G H p ε s R + K.highBendIntegral G H p ε s R =
        (∑ l, ∫ y, (W₂) H R (i₀ l) y * ∑ j ∈ Finset.range (p + 1), orderWeight j *
          K.crossFluxTerm G j ε (iteratedDeriv (p - j) (rise s)) l y) +
        orderWeight p * (∑ l, ∫ y, (W₂) H R (i₀ l) y * (G.value (i₀ l) y *
          (rise s (K.moment (i₀ l) y) * K.heightCapCoeff p ε l y))) -
        ∑ l, ∫ y, (W₂) H R (i₀ l) y *
          (G.value (i₀ l) y * K.baseDensity (iteratedDeriv (p + 1) (rise s)) l y) := by
  filter_upwards [(K.sum_cross_flux_limit G H hN hb hd ε hs hu).1,
    K.high_band_integrable G H hN hb hd ε hs hu] with R hf hU
  have he (l : b₀) := integral_high_balance (r := orderWeight p)
    (D := fun y => (W₂) H R (i₀ l) y * K.highBend G p ε s l y)
    (hf l) ((K.high_base_height G H p s l).2.1 R) ((K.high_cap_height G H p ε s l).2.1 R)
    (hU l) (by
      intro y
      rw [← mul_add, K.high_flux_balance]
      dsimp only
      ring)
  refine ⟨fun l => (he l).1, ?_⟩
  rw [highBandIntegral, highBendIntegral, ← Finset.sum_add_distrib,
    Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun l _ => (he l).2

theorem high_flux_limit (H : Height hr₁) (hN : GoodPotential hr₁ K.N)
    (hb : K.HeightBound H) {p : ℕ} (hd : p < d₀) (ε : ℝ) {s : ℝ}
    (hs : 0 < s) (hu : 3 * s ≤ a / 4) :
    Tendsto (fun R => K.highBandIntegral G H p ε s R + K.highBendIntegral G H p ε s R)
      atTop (𝓝 (orderWeight p * K.highCapMass G p ε s - K.highBaseMass G p s)) := by
  have hf := (K.sum_cross_flux_limit G H hN hb hd ε hs hu).2
  have hg := tendsto_finsetSum Finset.univ (fun l _ => (K.high_base_height G H p s l).2.2)
  have hc := tendsto_finsetSum Finset.univ (fun l _ => (K.high_cap_height G H p ε s l).2.2)
  have ht := (hf.add (hc.const_mul (orderWeight p))).sub hg
  rw [zero_add] at ht
  exact ht.congr' ((K.high_flux_integral G H hN hb hd ε hs hu).mono fun _ h => h.2.symm)

end MeasuredCut
end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
