import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicManyFactor
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicManyTailControl
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicManySplit

/-! Estimate all differentiated factors of the passive weight at the common scale. -/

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

set_option maxHeartbeats 1200000 in
-- Expand the full passive product and the active bend in the same chart.
theorem many_cross (hc : ∀ i, ContinuousOn (E.form i) ((Y₀).chart i))
    (hK : ActualReflection hr₁ K.J) (hN : GoodPotential hr₁ K.N)
    (hL : ∀ j, ActualReflection hr₁ (L j).J) (hM : ∀ j, GoodPotential hr₁ (L j).N)
    (h₀ : ∀ j, τ j 0 ≠ 0) (h₁ : ∀ j, τ j 0 ≠ t.succ)
    (ε : ℝ) (l : b₀) (j r : ℕ) :
    ∃ B : V → ℝ, Integrable B ∧ (∀ y, 0 ≤ B y) ∧
      ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ (hs : 0 < s) (hu : 3 * s ≤ a / 4),
        let G := K.manyWeight u L τ hK hL k hs hu
        ∀ y ∈ interior hr (i₀ l),
          ‖iteratedDeriv r (rise s) (K.moment (i₀ l) y) *
            K.manyBend E G ε j l y‖ ≤ s * B y := by
  classical
  let J := ∑ b, k b
  let D (b : ι) := (∏ x ∈ Finset.univ.erase b, (high_profile (k x)).choose) *
    (high_profile (k b + 1)).choose
  have hd (b : ι) : 0 ≤ D b := mul_nonneg
    (Finset.prod_nonneg fun x _ => (high_profile (k x)).choose_spec.1)
    (high_profile _).choose_spec.1
  choose B hi hn hh using fun b =>
    K.many_tail_bound (L b) hK hN (hL b) (hM b) (τ b) (h₀ b) (h₁ b) E.form hc ε l (r + J + 2)
  let A := (high_profile r).choose
  have ha : 0 ≤ A := (high_profile r).choose_spec.1
  refine ⟨fun y => ∑ b, A * D b * B b y,
    integrable_finsetSum _ fun b _ => (hi b).const_mul _,
    fun y => Finset.sum_nonneg fun b _ => mul_nonneg (mul_nonneg ha (hd b)) (hn b y),?_⟩
  filter_upwards [eventually_all.mpr hh] with s h hs hu G y hy
  dsimp only [G,manyBend]
  rw [K.many_bend u L τ hK hL k hs hu _ hy,Finset.mul_sum,Finset.mul_sum,Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun b _ => ?_)
  have hz : 0 ≤ s * (A * D b * B b y) :=
    mul_nonneg hs.le (mul_nonneg (mul_nonneg ha (hd b)) (hn b y))
  by_cases hm : s / 2 ≤ K.moment (i₀ l) y
  · by_cases ho : K.otherMoment (τ b) (u b) (i₀ l) y ∈ Ioo (s / 2) (3 * s)
    · rw [mul_left_comm (((V₀).normalized S₀ l).realWeight y)]
      exact many_bend_cost r J hs (hn b y) (K.many_factor_bound u τ k hs _ y b)
        (h b y hy hm ho.2.le j)
    rw [K.many_factor_off u τ k hs _ y b ho,zero_mul,mul_zero,mul_zero,norm_zero]
    exact hz
  rw [many_rise_left hs (le_of_not_ge hm) r,zero_mul,norm_zero]
  exact hz

end Drop.MeasuredCut
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
