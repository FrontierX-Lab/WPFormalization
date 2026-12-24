import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicHighTailRate

/-! Uniform decay of the second Stokes exchange error for every height cutoff. -/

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

theorem high_bend_rate (hK : ActualReflection h₂ K.J) (hN : GoodPotential h₂ K.N)
    (hL : ActualReflection h₂ L.J) (hM : GoodPotential h₂ L.N)
    (E : FixedClosed h₁) (hE : E.ChartBounded)
    (p q : ℕ) (ε : ℝ) (l : b₀) :
    ∃ B : V → ℝ, Integrable B ∧ (∀ y, 0 ≤ B y) ∧
      ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ (hs : 0 < s) (hu : 3 * s ≤ b / 4),
        let W := K.fixedOtherRise L hK hL τ hs hu
        ∀ y ∈ interior h₁ (i₀ l), ‖K.highFixedBend E W p q ε (s ^ 2) l y‖ ≤ s * B y := by
  let S := ((V₀).piece l).realSupport
  choose δ B hd hi hn hh using fun r : S =>
    K.high_tail_local_rate (hr := hr) L hK hN hL hM E hE p q ε l
      (((V₀).piece l).inside r.property)
  obtain ⟨A,hA⟩ := ((V₀).piece l).compactReal.elim_nhds_subcover' _ fun y hy => hh ⟨y,hy⟩
  have hnn (y : V) := Finset.sum_nonneg (s := A) fun p _ => hn p y
  refine ⟨fun y => ∑ p ∈ A, B p y,integrable_finsetSum _ fun p _ => hi p,hnn,?_⟩
  have hδ : ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ p ∈ A, s < δ p :=
    (eventually_all_finset A).mpr fun p _ =>
      eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds (hd p))
  filter_upwards [hδ] with s hs' hs hu W y hy
  by_cases hw : ((V₀).normalized S₀ l).realWeight y = 0
  · simp only [highFixedBend,hw,zero_mul,mul_zero,Finset.sum_const_zero,norm_zero]
    exact mul_nonneg hs.le (hnn y)
  have ht := ((V₀).normalized S₀ l).supportReal hw
  obtain ⟨p,hp⟩ := Set.mem_iUnion.mp (hA ht)
  obtain ⟨hp,hpy⟩ := Set.mem_iUnion.mp hp
  exact (hpy hy ht s hs hu (hs' p hp)).trans (mul_le_mul_of_nonneg_left
    (Finset.single_le_sum (f := fun p => B p y) (fun p _ => hn p y) hp) hs.le)

theorem high_bend_control (hK : ActualReflection h₂ K.J) (hN : GoodPotential h₂ K.N)
    (hL : ActualReflection h₂ L.J) (hM : GoodPotential h₂ L.N)
    (E : FixedClosed h₁) (hE : E.ChartBounded)
    (H : Height h₂) (p q : ℕ) (ε : ℝ) :
    ∃ C : ℝ, ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ (hs : 0 < s) (hu : 3 * s ≤ b / 4),
      let W := K.fixedOtherRise L hK hL τ hs hu
      ∀ R, ‖∑ l, ∫ y, heightWeight (hr := h₁) H R (i₀ l) y *
        K.highFixedBend E W p q ε (s ^ 2) l y‖ ≤ s * C := by
  choose B hi hn ht using K.high_bend_rate (hr := hr) L hK hN hL hM E hE p q ε
  refine ⟨∑ l, ∫ y, B l y,?_⟩
  filter_upwards [eventually_all.mpr ht] with s h hs hu W R
  rw [Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ => ?_)
  rw [← integral_const_mul]
  refine norm_integral_le_of_norm_le ((hi l).const_mul s) ?_
  filter_upwards [small_full h₁ l] with y hy
  by_cases hw : ((V₀).normalized S₀ l).realWeight y = 0
  · simp only [highFixedBend,hw,zero_mul,mul_zero,Finset.sum_const_zero,norm_zero]
    exact mul_nonneg hs.le (hn l y)
  obtain ⟨hv,hv'⟩ := height_bound (hr := h₁) H R (i₀ l) y
  rw [norm_mul,Real.norm_of_nonneg hv]
  exact (mul_le_of_le_one_left (norm_nonneg _) hv').trans (h l hs hu y (hy hw))

end Drop.MeasuredCut
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
