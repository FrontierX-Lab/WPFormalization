import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicManyWeightBend
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicFoldGlobal

/-! The active annulus absorbs the total derivative order of the passive product. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter MeasureTheory
open scoped _root_.Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale Forget Pieces Forget.Descent WP.External.TopPairing
open Collision (stable_succ)
open Physical OpenSmoothChartArrows WP.External Weak Physical.Boundary
open WP.V5.GenuineChildCut Set
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Statements WP.V5.Local.Representation
open WP.V5.Local.Joint WPSource
open Physical.SmoothCurves Physical.Holonomy Physical.Holonomy.Goldman
open Physical.Holonomy.Goldman.Periods
open Pieces.Moving.FibreIntegral Physical.Liouville BorderedWP Origin
open Drop Drop.Extension Drop.Genus Pieces.Moving
open WP.V5.Local.BorderedSource WP.V5.BoundaryRelabelProposal Physical.Surgery
open Surface Forget.Fibre Forget.Fibre.System Relative
attribute [local instance] finiteType
open Sparse

namespace Drop.MeasuredCut

variable {g n : ℕ} {hr : 2 < 2 * g + n} {t : Fin n} {a : ℝ} (K : MeasuredCut hr t a)
local notation "hr₁" => stable_succ hr
local notation "I₁" => Index (families hr₁)
local notation "d₁" => WP.dimension g (n + 1)
local notation "V" => RealModel d₁

variable {ι : Type*} [Fintype ι] (u : ι → Fin n) (L : ∀ j, MeasuredCut hr (u j) a)
    (τ : ι → Equiv.Perm (Fin (n + 1))) (k : ι → ℕ)

local notation "Y₀" => realDiagram (arrows hr)
local notation "V₀" => cover hr
local notation "b₀" => Fin (Exists.choose (finite hr))
local notation "i₀" b:max => Cutoff.target (FiniteCover.piece V₀ b)

private theorem many_main_cost (J r : ℕ) {s m g d u c A D b : ℝ}
    (hs : 0 < s) (hm : 0 < m) (hm' : m ≤ 3 * s) (hb : 0 ≤ b)
    (hg : ‖g‖ * s ^ J ≤ A) (hd : ‖d‖ * s ^ (r + 1) ≤ D)
    (hu : ‖u‖ ≤ m ^ (J + r + 2) * b) :
    ‖g * (c * d * u)‖ ≤ s * ((3 ^ (J + r + 2) * (A * (‖c‖ * D))) * b) := by
  have hA := (mul_nonneg (norm_nonneg g) (pow_nonneg hs.le J)).trans hg
  have hD := (mul_nonneg (norm_nonneg d) (pow_nonneg hs.le (r + 1))).trans hd
  have hu' := hu.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hm.le hm' _) hb)
  rw [norm_mul,norm_mul,norm_mul]
  calc
    _ ≤ ‖g‖ * (‖c‖ * ‖d‖ * ((3 * s) ^ (J + r + 2) * b)) := by gcongr
    _ = s * ((3 ^ (J + r + 2) * ((‖g‖ * s ^ J) * (‖c‖ * (‖d‖ * s ^ (r + 1))))) * b) := by
      rw [mul_pow,pow_add s,pow_add s,pow_succ s]
      ring
    _ ≤ _ := by gcongr

set_option maxHeartbeats 950000 in
-- No regularity of the passive potentials is needed in the diagonal term.
theorem many_main (E : FixedClosed hr) (hc : ∀ i, ContinuousOn (E.form i) ((Y₀).chart i))
    (hK : ActualReflection hr₁ K.J) (hN : GoodPotential hr₁ K.N)
    (hL : ∀ j, ActualReflection hr₁ (L j).J) (ε : ℝ) (l : b₀) (j : ℕ) (hj : j < d₁) (r : ℕ) :
    ∃ B : V → ℝ, Integrable B ∧ (∀ y, 0 ≤ B y) ∧
      ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ (hs : 0 < s) (hu : 3 * s ≤ a / 4),
        let G := K.manyWeight u L τ hK hL k hs hu
        ∀ y ∈ interior hr (i₀ l),
          ‖G.value (i₀ l) y * (orderFactor j *
            iteratedDeriv (r + 1) (rise s) (K.moment (i₀ l) y) *
              K.foldGapAt E.form ε l j y)‖ ≤ s * B y := by
  let J := ∑ x, k x
  let A := ∏ x, (high_profile (k x)).choose
  have hA : 0 ≤ A := Finset.prod_nonneg fun x _ => (high_profile (k x)).choose_spec.1
  obtain ⟨D,hD,hd⟩ := high_profile (r + 1)
  obtain ⟨δ,b,hδ,hi,hb,hg⟩ := K.fold_majorant E.form hc hK hN ε l j hj (J + r)
  let C : ℝ := 3 ^ (J + r + 2) * (A * (‖orderFactor j‖ * D))
  have hC : 0 ≤ C := by unfold C; positivity
  refine ⟨fun y => C * b y,hi.const_mul C,fun y => mul_nonneg hC (hb y),?_⟩
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds
    (gt_mem_nhds (by positivity : 0 < δ / 3))] with s hsδ hs hu G y hy
  let m := K.moment (i₀ l) y
  by_cases hm : m ∈ Ioo (s / 2) (3 * s)
  · have hm₀ := (half_pos hs).trans hm.1
    have hmδ := hm.2.trans ((lt_div_iff₀' (by norm_num : (0 : ℝ) < 3)).mp hsδ)
    exact many_main_cost J r hs hm₀ hm.2.le (hb y)
      (K.many_bound u L τ hK hL k hs hu (i₀ l) y) (hd s m hs) (hg y hy hm₀ hmδ)
  rw [order_rise_off hs hm r,mul_zero,zero_mul,mul_zero,norm_zero]
  exact mul_nonneg hs.le (mul_nonneg hC (hb y))

end Drop.MeasuredCut
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
