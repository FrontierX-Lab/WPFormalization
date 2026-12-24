import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicCrossTailWaist
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicCrossTailSample

/-! A locally integrable bound on both fixed angular coefficients. -/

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

open Physical.Weak.Annuli

set_option maxHeartbeats 1800000 in
-- Use the same spin energy for all polynomial samples in the two curvatures.
theorem tail_bend_local (hN : GoodPotential h₂ K.N) (ε : ℝ) (l : b₀)
    {C F D R U : ℝ} (hC : 0 ≤ C) (hF : 0 ≤ F) (hR : 0 ≤ R) (hU : 0 ≤ U)
    (hx : x ∈ (Y₂).chart (i₀ l)) :
    let i := i₀ l
    let w := ((V₀).normalized S₀ l).realWeight
    let β := collisionAngular h₁ t.succ ε i
    ∃ B : V → ℝ, Integrable B ∧ (∀ y, 0 ≤ B y) ∧
      ∀ᶠ y in 𝓝 x, y ∈ interior h₁ i →
        let Q := Ω₁ i y
        ∀ (m : ℝ) (Y : V) (ξ : V →L[ℝ] ℝ), 0 < m → m ≤ K.moment i y →
          ‖β y ![Y]‖ ≤ C * m ^ 2 → ‖Y‖ ≤ D * m ^ 3 →
          (∀ v, ((ξ + capSlot Q Y) v) ^ 2 ≤ F * m ^ 6 * Q ![v,J₀ v]) →
          ∀ A T : Alt d₂ 2, ‖A‖ ≤ R → ‖T‖ ≤ U → ∀ n' k : ℕ,
            ‖w y * fixedBend Q A T (β y) ξ n' k‖ ≤ m ^ 2 * (tailFactor d₂ n' k * B y) := by
  intro i w β
  let W := ‖w x‖ + 1
  let S := (d₂ : ℝ) * (R + U)
  have hW : 0 < W := by unfold W; positivity
  have hS : 0 ≤ S := by unfold S; positivity
  have hw : ContinuousAt w x := ((V₀).normalized S₀ l).smoothReal.continuous.continuousAt
  obtain ⟨ρ,B,hB,hM,hpole⟩ := K.cross_spin hN ε hx
  obtain ⟨b',A,ho,hp,hi,hd⟩ := hM (1 + S + (2 * (F + (S * D) ^ 2) + B)) (by positivity)
  let Z := A ∩ smoothOpen h₂ i
  let G := Z.indicator (fun y => ‖b' y‖)
  have hi' : Integrable G :=
    (integrable_indicator_iff (ho.inter (smooth_open h₂ i)).measurableSet).mpr hi.norm
  have hg (y : V) : 0 ≤ G y := Set.indicator_nonneg (fun _ _ => norm_nonneg _) _
  have hq₀ : Integrable (fun y => w y * liouville (Ω₁ i y)) :=
    (K.base_integrable (f := fun _ => 1) continuous_const l).congr
      (Eventually.of_forall fun y => by rw [baseDensity,one_mul]; rfl)
  refine ⟨fun y => C * (W * G y + ‖w y * liouville (Ω₁ i y)‖) + W * G y,
    (((hi'.const_mul W).add hq₀.norm).const_mul C).add (hi'.const_mul W),
    fun y => by have := hg y; positivity,?_⟩
  filter_upwards [ho.mem_nhds hp,hpole,hw.norm.eventually
    (gt_mem_nhds (show ‖w x‖ < W from lt_add_one _))] with y hy hβ hw' hi
  intro Q m Y ξ hm hm' he hY hz A' T hA hT n' k
  have hys : y ∈ smoothOpen h₂ i := ⟨((select h₁).choose i).inside hi.1,hi.2.2⟩
  let H := spinEnergy K.N i ρ y
  have hctrl := energy_control hys (hN.1 _ _ hys) ρ
  have hu (v : V) : ‖v‖ ^ 2 ≤ H v := (hctrl.1 v).trans (le_max_left ..)
  have hq : Controlled H 1 Q := by
    intro v z
    exact (hctrl.2.2 v z).trans (mul_le_mul_of_nonneg_left
      (add_le_add (le_max_left ..) (le_max_left ..)) zero_le_one)
  have hp' (v : V) : (m * ‖β y ![v]‖) ^ 2 ≤ B * H v :=
    (pow_le_pow_left₀ (mul_nonneg hm.le (norm_nonneg _))
      (mul_le_mul_of_nonneg_right hm' (norm_nonneg _)) 2).trans (hβ hi v)
  have hz' (v : V) : ((ξ + capSlot Q Y) v) ^ 2 ≤ F * m ^ 6 * H v := by
    refine (hz v).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    unfold Q
    rw [K.N.curvature_apply i hys]
    exact (mass_axis hys (hN.1 _ _ hys) (Annuli.normal ρ y) v).2.2.2.trans (le_max_left ..)
  refine tail_sample_bound hA hT n' k ?_
  intro P hP
  refine tail_stationary_bound hm hP hu hY hz' hp' he hw'.le hq hF hB ?_
  intro _ X Z' T' hX hZ hT'
  unfold G
  rw [Set.indicator_of_mem (show y ∈ Z from ⟨hy,hys⟩)]
  exact (hd y ⟨hy,hys⟩ _ _ _ hX hZ hT').trans (le_abs_self _)

end Drop.MeasuredCut
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
