import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicManyEstimate
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicManyCross
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicManyWeightMain

/-! A single Stokes step with any finite number of passive axes. -/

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

variable {g n : ℕ} {hr : 2 < 2 * g + n} {t : Fin n} {a : ℝ} (K : MeasuredCut hr t a)
local notation "hr₁" => stable_succ hr
local notation "d₁" => WP.dimension g (n + 1)
local notation "V" => RealModel d₁
local notation "c₁" => complexify d₁
local notation "I₁" => Index (families hr₁)

local notation "P₁" => actualWPPeripheral g (n + 1) hr₁
local notation "D₁" => actualWPPants g (n + 1) hr₁
local notation "Raw" => BorderedWP.MarkedRepresentation (P₁) 0
local notation "Y₁" i:max z:max => Pieces.curve (domains hr₁) i (c₁ z)
attribute [local instance] finiteType
open Sparse
local notation "Y₀" => realDiagram (arrows hr)
local notation "J₀" => SmoothCurves.rotation d₁

open Physical.Weak Forget.Descent WP.External.TopPairing
local notation "S₀" => arrows hr
local notation "V₀" => cover hr
local notation "b₀" => Fin (Exists.choose (finite hr))
local notation "i₀" b:max => Cutoff.target (FiniteCover.piece V₀ b)
local notation "Ω₁" i:max y:max => K.N.metrics.curvature 0 i y

variable {ι : Type*} [Fintype ι] (u : ι → Fin n) (L : ∀ j, MeasuredCut hr (u j) a)
    (τ : ι → Equiv.Perm (Fin (n + 1))) (k : ι → ℕ)
variable (E : FixedClosed hr)

theorem many_joint_bound (hc : ∀ i, ContinuousOn (E.form i) ((Y₀).chart i))
    (hK : ActualReflection hr₁ K.J) (hN : GoodPotential hr₁ K.N)
    (hL : ∀ j, ActualReflection hr₁ (L j).J) (hM : ∀ j, GoodPotential hr₁ (L j).N)
    (h₀ : ∀ j, τ j 0 ≠ 0) (h₁ : ∀ j, τ j 0 ≠ t.succ)
    (ε : ℝ) (l : b₀) (q : ℕ) (hd : q < d₁) :
    ∃ B : V → ℝ, Integrable B ∧ (∀ y, 0 ≤ B y) ∧
      ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ (hs : 0 < s) (hu : 3 * s ≤ a / 4),
        let G := K.manyWeight u L τ hK hL k hs hu
        ∀ y ∈ interior hr (i₀ l),
          ‖∑ j ∈ Finset.range (q + 1), K.manyResidual E G ε q s l j y‖ ≤ s * B y := by
  choose A hi hn ha using fun j : Fin (q + 1) =>
    K.many_main u L τ k E hc hK hN hL ε l j (lt_of_le_of_lt (Nat.le_of_lt_succ j.isLt) hd)
      (q - j.val)
  choose B hi' hn' hb using fun j : Fin (q + 1) =>
    K.many_cross u L τ k E hc hK hN hL hM h₀ h₁ ε l j (q - j.val)
  refine ⟨fun y => ∑ j : Fin (q+1), (A j y + ‖orderWeight j‖ * B j y),
    integrable_finsetSum _ fun j _ => (hi j).add ((hi' j).const_mul _),
    fun y => Finset.sum_nonneg fun j _ =>
      add_nonneg (hn j y) (mul_nonneg (norm_nonneg _) (hn' j y)),?_⟩
  filter_upwards [eventually_all.mpr ha,eventually_all.mpr hb] with s h h' hs hu G y hy
  rw [← Fin.sum_univ_eq_sum_range,Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [manyResidual,mul_add]
  refine (norm_add_le _ _).trans (add_le_add (h j hs hu y hy) ?_)
  rw [mul_assoc (orderWeight _),norm_mul,mul_left_comm s]
  exact mul_le_mul_of_nonneg_left (h' j hs hu y hy) (norm_nonneg _)

theorem many_step_rate (hc : ∀ i, ContinuousOn (E.form i) ((Y₀).chart i))
    (hK : ActualReflection hr₁ K.J) (hN : GoodPotential hr₁ K.N)
    (hL : ∀ j, ActualReflection hr₁ (L j).J) (hM : ∀ j, GoodPotential hr₁ (L j).N)
    (h₀ : ∀ j, τ j 0 ≠ 0) (h₁ : ∀ j, τ j 0 ≠ t.succ)
    (ε : ℝ) (q : ℕ) (hd : q < d₁) :
    ∃ C : ℝ, ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ (hs : 0 < s) (hu : 3 * s ≤ a / 4),
      let G := K.manyWeight u L τ hK hL k hs hu
      ‖K.manyMass E G ε 0 (q+1) s + orderWeight q * K.manyMass E G ε (q+1) 0 s‖ ≤ s * C := by
  choose B hi hn hb using fun l => K.many_joint_bound u L τ k E hc hK hN hL hM h₀ h₁ ε l q hd
  refine ⟨∑ l, ∫ y, B l y,?_⟩
  filter_upwards [eventually_all.mpr hb] with s h hs hu G
  exact K.many_estimate E G hc hN q hd ε hs hu B hi hn (fun l => h l hs hu)

end Drop.MeasuredCut
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
