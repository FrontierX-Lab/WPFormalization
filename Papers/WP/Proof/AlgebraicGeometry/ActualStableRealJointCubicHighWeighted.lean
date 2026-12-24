import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicHighSplit
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicJointWeightedSquareLimit

/-! Both cutoffs tend to one in the integral of each fixed curvature coefficient. -/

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

variable (E : FixedClosed hr) (p q : ℕ)
local notation "W₂" => heightWeight (hr := hr)

def highMass (ε : ℝ) :=
  ∑ l, ∫ y, K.highDensity E p q ε l y

def weightedHighMass (τ : Equiv.Perm (Fin (n + 1))) (u : Fin n) (ε s : ℝ) :=
  ∑ l, ∫ y, rise s (K.otherMoment τ u (i₀ l) y) *
    (rise (s ^ 2) (K.moment (i₀ l) y) * K.highDensity E p q ε l y)

theorem high_integrable (hc : ∀ i, ContinuousOn (E.form i) ((Y₀).chart i))
    (ε : ℝ) (l : b₀) :
    Integrable (K.highDensity E p q ε l) :=
  K.fold_volume E.form (fixedCollision hr t ε).form hc
    (fun i => ((localized hr t ε).curvature.property.1 i).continuousOn.neg) l (p + 1) (q + 1)

section
variable (τ : Equiv.Perm (Fin (n + 1))) (u : Fin n)

def weightedHighDensity (ε s : ℝ) (l : b₀) (y : V) :=
  rise s (K.otherMoment τ u (i₀ l) y) *
    (rise (s ^ 2) (K.moment (i₀ l) y) * K.highDensity E p q ε l y)

theorem weighted_high_norm (ε s : ℝ) (l : b₀) (y : V) :
    ‖K.weightedHighDensity E p q τ u ε s l y‖ ≤ ‖K.highDensity E p q ε l y‖ := by
  have hb (r x : ℝ) : ‖rise r x‖ ≤ 1 := by
    rw [rise, Real.norm_eq_abs, abs_of_nonneg (Real.smoothTransition.nonneg _)]
    exact Real.smoothTransition.le_one _
  rw [weightedHighDensity,norm_mul,norm_mul]
  exact (mul_le_of_le_one_left (by positivity) (hb _ _)).trans
    (mul_le_of_le_one_left (norm_nonneg _) (hb _ _))

theorem weighted_high_integrable (hc : ∀ i, ContinuousOn (E.form i) ((Y₀).chart i))
    (ε s : ℝ) (l : b₀) :
    Integrable (K.weightedHighDensity E p q τ u ε s l) := by
  have hi := K.high_integrable E p q hc ε l
  refine hi.norm.mono' ?_ (Eventually.of_forall (K.weighted_high_norm E p q τ u ε s l))
  exact ((rise_smooth s).continuous.measurable.comp
    (K.other_measurable τ u _)).aestronglyMeasurable.mul
      (((rise_smooth (s ^ 2)).continuous.measurable.comp
        (K.moment_measurable _)).aestronglyMeasurable.mul hi.aestronglyMeasurable)

theorem weighted_high_height (H : Height hr₁)
    (hc : ∀ i, ContinuousOn (E.form i) ((Y₀).chart i)) (ε s : ℝ) :
    (∀ R l, Integrable fun y =>
      (W₂) H R (i₀ l) y * K.weightedHighDensity E p q τ u ε s l y) ∧
    Tendsto (fun R => ∑ l, ∫ y, (W₂) H R (i₀ l) y *
      K.weightedHighDensity E p q τ u ε s l y) atTop (𝓝 (K.weightedHighMass E p q τ u ε s)) := by
  let G : CrossWeight hr :=
    { value := fun _ _ => 1
      smooth := fun _ _ _ => contDiffAt_const
      invariant := fun _ _ _ _ => rfl
      bounded := ⟨1, fun _ _ _ => norm_one.le⟩ }
  have hi (l : b₀) := (G.height_limit H l (K.weighted_high_integrable E p q τ u hc ε s l)
    (by intro y hy; simp only [weightedHighDensity,highDensity,hy,zero_mul,mul_zero])).2
  simp only [G,one_mul] at hi
  exact ⟨fun R l => (hi l).1 R, tendsto_finsetSum Finset.univ (fun l _ => (hi l).2)⟩

end

theorem weighted_high_limit {u : Fin n} {b : ℝ} (L : MeasuredCut hr u b)
    (hK : ActualReflection hr₁ K.J) (hL : ActualReflection hr₁ L.J)
    (hc : ∀ i, ContinuousOn (E.form i) ((Y₀).chart i))
    (τ : Equiv.Perm (Fin (n + 1))) (ε : ℝ) :
    Tendsto (K.weightedHighMass E p q τ u ε) (𝓝[>] 0) (𝓝 (K.highMass E p q ε)) := by
  have ht : Tendsto (fun s : ℝ => s ^ 2) (𝓝[>] 0) (𝓝 0) := by
    simpa only [id_eq, zero_pow (by decide : 2 ≠ 0)] using
      (tendsto_id.mono_right nhdsWithin_le_nhds : Tendsto id (𝓝[>] (0 : ℝ)) (𝓝 0)).pow 2
  change Tendsto (fun s => ∑ l, ∫ y, K.weightedHighDensity E p q τ u ε s l y) _
    (𝓝 (∑ l, ∫ y, K.highDensity E p q ε l y))
  refine tendsto_finsetSum Finset.univ fun l _ => ?_
  have hi := K.high_integrable E p q hc ε l
  refine tendsto_integral_filter_of_dominated_convergence (fun y => ‖K.highDensity E p q ε l y‖)
    (Eventually.of_forall fun s =>
      (K.weighted_high_integrable E p q τ u hc ε s l).aestronglyMeasurable)
    (Eventually.of_forall fun s => Eventually.of_forall (K.weighted_high_norm E p q τ u ε s l))
    hi.norm ?_
  filter_upwards [small_full hr l] with y hy
  apply tendsto_const_nhds.congr'
  by_cases hw : ((V₀).normalized S₀ l).realWeight y = 0
  · filter_upwards with s
    simp only [weightedHighDensity,highDensity,hw,zero_mul,mul_zero]
  have h₁ := K.other_positive L hK hL τ _ (hy hw)
  have h₂ := K.moment_pos _ (hy hw)
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (half_pos h₁)),
    ht.eventually (gt_mem_nhds (half_pos h₂))] with s hs hs₁ hs₂
  change 0 < s at hs
  change s < K.otherMoment τ u (i₀ l) y / 2 at hs₁
  change s ^ 2 < K.moment (i₀ l) y / 2 at hs₂
  rw [weightedHighDensity,rise_right hs (show 2 * s ≤ K.otherMoment τ u (i₀ l) y by linarith),
    rise_right (pow_pos hs 2) (show 2 * s ^ 2 ≤ K.moment (i₀ l) y by linarith),
    one_mul,one_mul]

end Drop.MeasuredCut
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
