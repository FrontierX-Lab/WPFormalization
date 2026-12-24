import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicCrossTailLocal

/-! Compare the twelfth power at the slower scale with the two powers of the faster one. -/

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

theorem tail_bend_scale {q s : ℝ} (hs : 0 < s) (hs' : s ≤ 1)
    (hq : 0 < q) (hq' : q ≤ 3 * s) :
    q ^ 12 ≤ (9 : ℝ) ^ 6 * (s ^ 2) ^ 6 ∧
    q ^ 12 ≤ (9 : ℝ) ^ 6 * (s ^ 2) ^ 3 ∧
    q ^ 12 ≤ (9 : ℝ) ^ 6 * (s ^ 2) ^ 2 := by
  have h : q ^ 12 ≤ (9 : ℝ) ^ 6 * (s ^ 2) ^ 6 := by
    rw [show (12 : ℕ) = 2 * 6 by decide,pow_mul,← mul_pow]
    exact pow_le_pow_left₀ (sq_nonneg _) (by nlinarith) _
  have h' : s ^ 2 ≤ 1 := pow_le_one₀ hs.le hs'
  exact ⟨h,h.trans (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (sq_nonneg s)
    h' (by decide)) (by positivity)),h.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one (sq_nonneg s) h' (by decide)) (by positivity))⟩

private theorem tail_bend_cost_aux {p q s A B D : ℝ} (hs : 0 < s)
    (hp : ‖p‖ * s ^ 2 ≤ A) (hq : ‖q‖ * s ≤ B)
    {r : ℝ} (hr' : ‖r‖ ≤ (s ^ 2) ^ 2 * D) :
    ‖p * (q * r)‖ ≤ s * (A * B * D) := by
  have hA := (by positivity : 0 ≤ ‖p‖ * s ^ 2).trans hp
  have hD := nonneg_of_mul_nonneg_right ((norm_nonneg _).trans hr')
    (by positivity : 0 < (s ^ 2) ^ 2)
  rw [norm_mul,norm_mul]
  calc
    _ ≤ ‖p‖ * (‖q‖ * ((s ^ 2) ^ 2 * D)) := by gcongr
    _ = s * ((‖p‖ * s ^ 2) * (‖q‖ * s) * D) := by ring
    _ ≤ _ := by gcongr

theorem tail_bend_cost (d : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s x q B f g : ℝ, 0 < s → s ≤ 1 →
      ‖f‖ ≤ (s ^ 2) ^ 2 * (tailFactor d 2 0 * B) →
      ‖g‖ ≤ (s ^ 2) ^ 2 * (tailFactor d 2 1 * B) →
      ‖deriv (rise (s ^ 2)) x * (deriv (rise s) q * f) -
        2 * (rise (s ^ 2) x * (deriv (rise s) q * g))‖ ≤ s * (C * B) := by
  obtain ⟨A,hA,hp⟩ := slow_profile 0 (by decide)
  obtain ⟨D,hD,hd⟩ := slow_profile 1 (by decide)
  have h₀ := tailFactor_nonneg d 2 0
  have h₁' := tailFactor_nonneg d 2 1
  refine ⟨D * D * tailFactor d 2 0 + 2 * (A * D * tailFactor d 2 1),by positivity,?_⟩
  intro s x q B f g hs hs' hf hg
  have hs₂ := pow_le_one₀ hs.le hs' (n := 2)
  have hq : ‖deriv (rise s) q‖ * s ≤ D := by simpa using hd s q hs hs'
  have hu : ‖deriv (rise (s ^ 2)) x‖ * s ^ 2 ≤ D := by
    simpa using hd _ x (pow_pos hs 2) hs₂
  have hv : ‖rise (s ^ 2) x‖ * s ^ 2 ≤ A := by simpa using hp _ x (pow_pos hs 2) hs₂
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul (2 : ℝ),Real.norm_of_nonneg zero_le_two]
  exact (add_le_add (tail_bend_cost_aux hs hu hq hf) (mul_le_mul_of_nonneg_left
    (tail_bend_cost_aux hs hv hq hg) zero_le_two)).trans_eq (by ring)

end Drop.MeasuredCut
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
