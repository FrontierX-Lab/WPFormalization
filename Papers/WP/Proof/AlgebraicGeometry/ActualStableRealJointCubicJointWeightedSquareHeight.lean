import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicJointWeightedSquare
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicJointDensityFluxWeight

/-! The two moment cutoffs preserve integrability and allow the height cutoff to be removed. -/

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

variable {hr} {t : Fin n} {a : ℝ} (K : MeasuredCut hr t a) (E : FixedClosed hr)

local notation "W₂" => heightWeight (hr := hr)

variable (τ : Equiv.Perm (Fin (n + 1))) (u : Fin n)

def weightedSquareDensity (ε s : ℝ) (l : b₀) (y : V) :=
  rise s (K.otherMoment τ u (i₀ l) y) *
    (rise (s ^ 2) (K.moment (i₀ l) y) * K.fixedSquareDensity E ε l y)

theorem weighted_square_norm (ε s : ℝ) (l : b₀) (y : V) :
    ‖K.weightedSquareDensity E τ u ε s l y‖ ≤ ‖K.fixedSquareDensity E ε l y‖ := by
  have hb (r x : ℝ) : ‖rise r x‖ ≤ 1 := by
    rw [rise, Real.norm_eq_abs, abs_of_nonneg (Real.smoothTransition.nonneg _)]
    exact Real.smoothTransition.le_one _
  rw [weightedSquareDensity,norm_mul,norm_mul]
  exact (mul_le_of_le_one_left (by positivity) (hb _ _)).trans
    (mul_le_of_le_one_left (norm_nonneg _) (hb _ _))

theorem weighted_square_integrable (hc : ∀ i, ContinuousOn (E.form i) ((Y₀).chart i))
    (ε s : ℝ) (l : b₀) :
    Integrable (K.weightedSquareDensity E τ u ε s l) := by
  have hi := K.fixed_square_integrable E hc ε l
  refine hi.norm.mono' ?_ (Eventually.of_forall (K.weighted_square_norm E τ u ε s l))
  exact ((rise_smooth s).continuous.measurable.comp
    (K.other_measurable τ u _)).aestronglyMeasurable.mul
      (((rise_smooth (s ^ 2)).continuous.measurable.comp
        (K.moment_measurable _)).aestronglyMeasurable.mul hi.aestronglyMeasurable)

theorem weighted_square_height (H : Height hr₁)
    (hc : ∀ i, ContinuousOn (E.form i) ((Y₀).chart i)) (ε s : ℝ) :
    (∀ R l, Integrable fun y =>
      (W₂) H R (i₀ l) y * K.weightedSquareDensity E τ u ε s l y) ∧
    Tendsto (fun R => ∑ l, ∫ y, (W₂) H R (i₀ l) y *
      K.weightedSquareDensity E τ u ε s l y) atTop (𝓝 (K.weightedSquareMass E τ u ε s)) := by
  let G : CrossWeight hr :=
    { value := fun _ _ => 1
      smooth := fun _ _ _ => contDiffAt_const
      invariant := fun _ _ _ _ => rfl
      bounded := ⟨1, fun _ _ _ => norm_one.le⟩ }
  have hi (l : b₀) := (G.height_limit H l (K.weighted_square_integrable E τ u hc ε s l)
    (by intro y hy; simp only [weightedSquareDensity,fixedSquareDensity,hy,zero_mul,mul_zero])).2
  simp only [G,one_mul] at hi
  exact ⟨fun R l => (hi l).1 R, tendsto_finsetSum Finset.univ (fun l _ => (hi l).2)⟩

end MeasuredCut
end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
