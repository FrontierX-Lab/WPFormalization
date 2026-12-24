import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicManyTailLocal
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicHighTailScale
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicJointWeightedSquare
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicCrossFixedSide

/-! A transverse physical moment yields every power of the common scale. -/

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
local notation "h₂" => stable_succ hr
local notation "d₂" => WP.dimension g (n + 1)
local notation "V" => RealModel d₂
local notation "J₂" => Index (families h₂)
local notation "Y₂" => realDiagram (arrows hr)
local notation "S₀" => arrows hr
local notation "V₀" => cover hr
local notation "b₀" => Fin (Exists.choose (finite hr))
local notation "i₀" b:max => Cutoff.target (FiniteCover.piece V₀ b)
local notation "J₀" => SmoothCurves.rotation d₂
variable (K : MeasuredCut hr t a) (L : MeasuredCut hr u b)
local notation "Ω₁" i:max y:max => K.N.metrics.curvature 0 i y
variable {i j : Index (families (stable_succ hr))}
    {x : RealModel (WP.dimension g (n + 1))}

open Physical.Weak.Annuli

set_option maxHeartbeats 2200000 in
-- Match the angular, velocity and energy bounds at a common radius in the two charts.
theorem many_tail_local (hK : ActualReflection h₂ K.J) (hN : GoodPotential h₂ K.N)
    (hL : ActualReflection h₂ L.J) (hM : GoodPotential h₂ L.N)
    (τ : Equiv.Perm (Fin (n + 1))) (h₀ : τ 0 ≠ 0) (h₁ : τ 0 ≠ t.succ)
    (P : J₂ → V → Alt d₂ 2) (hP : ∀ i, ContinuousOn (P i) ((Y₂).chart i))
    (ε : ℝ) (l : b₀) (D : ℕ) (hx : x ∈ (Y₂).chart (i₀ l)) :
    ∃ (δ : ℝ) (B : V → ℝ), 0 < δ ∧ Integrable B ∧ (∀ y, 0 ≤ B y) ∧
      ∀ᶠ y in 𝓝 x, y ∈ interior hr (i₀ l) → y ∈ ((V₀).piece l).realSupport →
        ∀ s : ℝ, 0 < s → s < δ → s / 2 ≤ K.moment (i₀ l) y →
          K.otherMoment τ u (i₀ l) y ≤ 3 * s → ∀ k : ℕ,
          let i := i₀ l
          let w := ((V₀).normalized S₀ l).realWeight y
          ‖w * bendCoeff (Ω₁ i y + P i y) (-(localized hr t ε).curvature.val i y)
            (collisionAngular hr t ε i y) (fderiv ℝ (K.otherMoment τ u i) y) k‖ ≤
              s ^ D * B y := by
  obtain ⟨δ,C,A,F,hδ,hC,hA,hF,hv⟩ :=
    K.many_waist L hK hN hL hM τ h₀ h₁ hx ε (12 * (D + 1))
  obtain ⟨R,hR⟩ := ((V₀).piece l).compactReal.exists_bound_of_continuousOn
    ((hP (i₀ l)).mono (fun _ hy => ((V₀).piece l).inside hy))
  obtain ⟨U,hU,hT⟩ := fixed_collision_bounded (hr := hr) t ε l
  have hD : 0 ≤ highFactor D := by unfold highFactor; positivity
  obtain ⟨B,hI,hB,hb⟩ := K.many_bend_local hN ε l
    (C := C * highFactor D) (F := F * highFactor D) (D := A * highFactor D)
    (by positivity) (by positivity) (abs_nonneg R) hU hx
  have hf := manyFactor_nonneg d₂
  refine ⟨min 1 (δ / 3),fun y => manyFactor d₂ * B y,by positivity,hI.const_mul _,
    fun y => mul_nonneg hf (hB y),?_⟩
  filter_upwards [hv,hb] with y hv' hb' hi ht s hs hs' hr' hq k i w
  obtain ⟨hs₁,hsδ⟩ := lt_min_iff.mp hs'
  let q := K.otherMoment τ u i y
  let β := collisionAngular hr t ε i y
  let ξ := fderiv ℝ (K.otherMoment τ u i) y
  have hq₀ : 0 < q := K.other_positive L hK hL τ i hi
  have hqδ : q < δ := hq.trans_lt (by linarith)
  obtain ⟨v,hβ,hv₁,hζ⟩ := hv' hi hqδ
  have hsx (k : ℕ) (hk : k ≤ 6) := high_radius_scale D hs hs₁.le hq₀ hq hk
  obtain ⟨hpos,hsmall,ht'⟩ := high_radius_bounds D hs hs₁.le
  have hξ (z : V) : ((ξ + capSlot (Ω₁ i y) v) z) ^ 2 ≤
      F * highFactor D * highRadius D s ^ 6 * (Ω₁ i y) ![z,J₀ z] := by
    have hnn : 0 ≤ (Ω₁ i y) ![z,J₀ z] := nonneg_of_mul_nonneg_right
      ((sq_nonneg _).trans (hζ z)) (by positivity : 0 < F * q ^ (12 * (D + 1)))
    refine (hζ z).trans (mul_le_mul_of_nonneg_right ?_ hnn)
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hsx _ (le_refl 6)) hF.le
  have hβ' : ‖β ![v]‖ ≤ C * highFactor D * highRadius D s ^ 2 := by
    rw [mul_assoc]
    exact hβ.trans (mul_le_mul_of_nonneg_left (hsx _ (by decide : 2 ≤ 6)) hC.le)
  have hv₂ : ‖v‖ ≤ A * highFactor D * highRadius D s ^ 3 := by
    rw [mul_assoc]
    exact hv₁.trans (mul_le_mul_of_nonneg_left (hsx _ (by decide : 3 ≤ 6)) hA.le)
  have hm' : highRadius D s ≤ K.moment i y := hsmall.trans
    ((show s ^ 2 / 2 ≤ s / 2 by nlinarith).trans hr')
  have hres := hb' hi _ v ξ hpos hm' hβ' hv₂ hξ (P i y)
    (-(localized hr t ε).curvature.val i y) ((hR y ht).trans (le_abs_self _)) (hT _ ht hi) k
  refine hres.trans (mul_le_mul_of_nonneg_right ?_ (mul_nonneg hf (hB y)))
  have hh := pow_le_pow_of_le_one hpos.le ht' (show 1 ≤ 2 by decide)
  rw [pow_one] at hh
  exact hh.trans ((pow_le_pow_left₀ (by positivity : 0 ≤ s ^ 2 / 2)
    (show s ^ 2 / 2 ≤ s by nlinarith) (D + 1)).trans
      (pow_le_pow_of_le_one hs.le hs₁.le (Nat.le_succ D)))

end Drop.MeasuredCut
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
