import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicManyTailRate

/-! One integrable majorant on a chart for all the angular coefficients. -/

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

theorem many_tail_bound (hK : ActualReflection h₂ K.J) (hN : GoodPotential h₂ K.N)
    (hL : ActualReflection h₂ L.J) (hM : GoodPotential h₂ L.N)
    (τ : Equiv.Perm (Fin (n + 1))) (h₀ : τ 0 ≠ 0) (h₁ : τ 0 ≠ t.succ)
    (P : J₂ → V → Alt d₂ 2) (hP : ∀ i, ContinuousOn (P i) ((Y₂).chart i))
    (ε : ℝ) (l : b₀) (D : ℕ) :
    ∃ B : V → ℝ, Integrable B ∧ (∀ y, 0 ≤ B y) ∧
      ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ y ∈ interior hr (i₀ l),
        s / 2 ≤ K.moment (i₀ l) y →
          K.otherMoment τ u (i₀ l) y ≤ 3 * s → ∀ k : ℕ,
          let i := i₀ l
          let w := ((V₀).normalized S₀ l).realWeight y
          ‖w * bendCoeff (Ω₁ i y + P i y) (-(localized hr t ε).curvature.val i y)
            (collisionAngular hr t ε i y) (fderiv ℝ (K.otherMoment τ u i) y) k‖ ≤
              s ^ D * B y := by
  let S := ((V₀).piece l).realSupport
  choose δ B hd hi hn hh using fun r : S =>
    K.many_tail_local L hK hN hL hM τ h₀ h₁ P hP ε l D
      (((V₀).piece l).inside r.property)
  obtain ⟨A,hA⟩ := ((V₀).piece l).compactReal.elim_nhds_subcover' _ fun y hy => hh ⟨y,hy⟩
  have hnn (y : V) := Finset.sum_nonneg (s := A) fun p _ => hn p y
  refine ⟨fun y => ∑ p ∈ A, B p y,integrable_finsetSum _ fun p _ => hi p,hnn,?_⟩
  have hδ : ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ p ∈ A, s < δ p :=
    (eventually_all_finset A).mpr fun p _ =>
      eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds (hd p))
  filter_upwards [hδ,self_mem_nhdsWithin] with s hs' hs y hy hr' hq k i w
  have hs₀ : 0 < s := hs
  by_cases hw : w = 0
  · rw [hw,zero_mul,norm_zero]
    exact mul_nonneg (pow_nonneg hs₀.le D) (hnn y)
  have ht := ((V₀).normalized S₀ l).supportReal hw
  obtain ⟨p,hp⟩ := Set.mem_iUnion.mp (hA ht)
  obtain ⟨hp,hpy⟩ := Set.mem_iUnion.mp hp
  exact (hpy hy ht s hs₀ (hs' p hp) hr' hq k).trans (mul_le_mul_of_nonneg_left
    (Finset.single_le_sum (f := fun p => B p y) (fun p _ => hn p y) hp)
      (pow_nonneg hs₀.le D))

end Drop.MeasuredCut
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
