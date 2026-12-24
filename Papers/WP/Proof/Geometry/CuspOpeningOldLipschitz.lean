import Papers.WP.Proof.Geometry.CuspOpeningTilePasting
import Papers.WP.Proof.Geometry.ActualStarHarmonicTrial.ActualStarTrialLocalWeak
import Papers.WP.Proof.Geometry.HyperbolicMetric
import Papers.WP.Proof.Geometry.ActualCuspCutoff.OriginalHeatCutoff

/-! A globally hyperbolic Lipschitz old cutoff is Euclidean Lipschitz
on every positive lower strip in the literal upper-plane lift. Its
almost-everywhere differentiability and weak gradient follow directly
from Mathlib's proved real-variable theorems. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1700000
open Set MeasureTheory Filter
open scoped UpperHalfPlane MatrixGroups Topology

namespace WP.V5.CuspOpening
open WP.V5.Spectral.PlanarCutoffs (originalRealLift)
open WP.Geometry.HyperbolicModel
open WP.V5.Stage1.FermiCollar WP.V5.Stage1.FermiCollar.ClassicalTargets

theorem old_opening_plane_lift_projection (Γ : Subgroup SL(2,ℝ))
    (φ : OrbitSurface Γ → ℝ) (z : ℍ) :
    originalRealLift Γ φ (z.re,z.im) = φ (OrbitSurface.projection Γ z) := by
  unfold originalRealLift
  rw [dite_eq_left z.im_pos]
  rfl

theorem old_opening_plane_lift_eq_weak_planeLift (Γ : Subgroup SL(2,ℝ))
    (φ : OrbitSurface Γ → ℝ) :
    EqOn (fun p => (originalRealLift Γ φ p:ℂ))
      (planeLift Γ (fun q => (φ q:ℂ))) upperPlane := by
  intro p hp
  let z : ℍ := ⟨⟨p.1,p.2⟩,hp⟩
  change (originalRealLift Γ φ (z.re,z.im):ℂ) =
    planeLift Γ (fun q => (φ q:ℂ)) (z.re,z.im)
  rw [old_opening_plane_lift_projection,actual_planeLift_projection]

variable (Γ : Subgroup SL(2,ℝ)) [DiscreteTopology Γ]

theorem old_opening_plane_lift_lipschitzOn_above_bound {φ : OrbitSurface Γ → ℝ} {M : NNReal}
    (hφ : LipschitzWith M φ) {a : ℝ} (ha : 0 < a) :
    LipschitzOnWith ⟨2 * (M : ℝ) / a, by positivity⟩ (originalRealLift Γ φ) {p | a ≤ p.2} := by
  let D : NNReal := ⟨2*(M:ℝ)/a,by positivity⟩
  refine LipschitzOnWith.of_dist_le_mul ?_
  intro p hp q hq
  let z : ℍ := ⟨⟨p.1,p.2⟩,ha.trans_le hp⟩
  let w : ℍ := ⟨⟨q.1,q.2⟩,ha.trans_le hq⟩
  change dist (originalRealLift Γ φ (z.re,z.im))
    (originalRealLift Γ φ (w.re,w.im)) ≤ (D:ℝ)*dist p q
  rw [old_opening_plane_lift_projection,old_opening_plane_lift_projection]
  have hS : a ≤ Real.sqrt (z.im*w.im) := by
    apply (sq_le_sq₀ ha.le (Real.sqrt_nonneg _)).mp
    rw [Real.sq_sqrt (mul_nonneg z.im_pos.le w.im_pos.le),pow_two]
    exact mul_le_mul hp hq ha.le z.im_pos.le
  have hcx : dist (z:ℂ) (w:ℂ) ≤ 2*dist p q := by
    rw [dist_eq_norm]
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    change |p.1-q.1|+|p.2-q.2| ≤ _
    rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq]
    linarith only [le_max_left |p.1-q.1| |p.2-q.2|,le_max_right |p.1-q.1| |p.2-q.2|]
  calc
    _ ≤ (M:ℝ)*dist (OrbitSurface.projection Γ z) (OrbitSurface.projection Γ w) :=
      hφ.dist_le_mul _ _
    _ ≤ (M:ℝ)*dist z w := mul_le_mul_of_nonneg_left (OrbitSurface.dist_projection_le Γ z w) M.2
    _ ≤ (M:ℝ)*(dist (z:ℂ) (w:ℂ)/Real.sqrt (z.im*w.im)) :=
      mul_le_mul_of_nonneg_left (UpperHalfPlane.dist_le_dist_coe_div_sqrt z w) M.2
    _ ≤ (M:ℝ)*(2*dist p q/a) := by
      gcongr
    _ = _ := by
      change (M:ℝ)*(2*dist p q/a) = (2*(M:ℝ)/a)*dist p q
      ring

theorem old_opening_plane_lift_lipschitzOn_above {φ : OrbitSurface Γ → ℝ} {M : NNReal}
    (hφ : LipschitzWith M φ) {a : ℝ} (ha : 0 < a) :
    ∃ D : NNReal, LipschitzOnWith D (originalRealLift Γ φ) {p | a ≤ p.2} :=
  ⟨_, old_opening_plane_lift_lipschitzOn_above_bound Γ hφ ha⟩

theorem old_opening_plane_lift_lipschitz_on_compact {φ : OrbitSurface Γ → ℝ} {M : NNReal}
    (hφ : LipschitzWith M φ) (K : Set Plane) (hK : IsCompact K) (hUp : K ⊆ upperPlane) :
    ∃ D : NNReal, LipschitzOnWith D (originalRealLift Γ φ) K := by
  by_cases hn : K.Nonempty
  · obtain ⟨p,hp,hmin⟩ := hK.exists_isMinOn hn continuous_snd.continuousOn
    obtain ⟨D,hD⟩ := old_opening_plane_lift_lipschitzOn_above Γ hφ (hUp hp)
    exact ⟨D,hD.mono (fun _ hq => hmin hq)⟩
  · rw [not_nonempty_iff_eq_empty.mp hn]
    exact ⟨0,LipschitzOnWith.of_dist_le_mul (by simp)⟩

theorem old_opening_plane_lift_ae_differentiableAt {φ : OrbitSurface Γ → ℝ} {M : NNReal}
    (hφ : LipschitzWith M φ) :
    ∀ᵐ p ∂volume, p ∈ upperPlane → DifferentiableAt ℝ (originalRealLift Γ φ) p := by
  let V (n : ℕ) : Set Plane := {p | 1/((n:ℝ)+1) < p.2}
  have hV (n : ℕ) : IsOpen (V n) := isOpen_lt continuous_const continuous_snd
  have hEach (n : ℕ) : ∀ᵐ p ∂volume, p ∈ V n →
      DifferentiableAt ℝ (originalRealLift Γ φ) p := by
    obtain ⟨D,hD⟩ := old_opening_plane_lift_lipschitzOn_above Γ hφ
      (show 0 < 1/((n:ℝ)+1) by positivity)
    have hLift : LipschitzOnWith D (originalRealLift Γ φ) (V n) :=
      hD.mono (fun p hp => le_of_lt (show 1/((n:ℝ)+1) < p.2 from hp))
    filter_upwards [hLift.ae_differentiableWithinAt_of_mem (μ:=(volume:Measure Plane))]
      with q hq hqV
    exact (hq hqV).differentiableAt ((hV n).mem_nhds hqV)
  filter_upwards [ae_all_iff.mpr hEach] with p hp hpU
  obtain ⟨n,hn⟩ := exists_nat_one_div_lt (show 0 < p.2 from hpU)
  exact hp n hn

theorem old_opening_plane_lift_weak_gradient {φ : OrbitSurface Γ → ℝ} {M : NNReal}
    (hφ : LipschitzWith M φ) :
    let F := originalRealLift Γ φ
    IsWeakGradient Γ (fun q => (φ q:ℂ))
      (fun p => ((lineDeriv ℝ F p (1,0):ℝ):ℂ))
      (fun p => ((lineDeriv ℝ F p (0,1):ℝ):ℂ)) := by
  let F := originalRealLift Γ φ
  have hUp : IsOpen upperPlane := isOpen_lt continuous_const continuous_snd
  apply weakGradientOn_congr_function hUp.measurableSet (old_opening_plane_lift_eq_weak_planeLift Γ φ)
  apply weakGradientOn_of_compact_neighborhood
  intro Q hQ hQU
  by_cases hn : Q.Nonempty
  · obtain ⟨p,hp,hmin⟩ := hQ.exists_isMinOn hn continuous_snd.continuousOn
    let a := p.2/2
    let V : Set Plane := {p | a < p.2}
    have ha : 0 < a := half_pos (hQU hp)
    have hV : IsOpen V := isOpen_lt continuous_const continuous_snd
    have hQV : Q ⊆ V := by
      intro q hq
      change p.2/2 < q.2
      exact (half_lt_self (show 0 < p.2 from hQU hp)).trans_le (hmin hq)
    obtain ⟨D,hD⟩ := old_opening_plane_lift_lipschitzOn_above Γ hφ ha
    have hL : LipschitzOnWith D F V := hD.mono (fun _ hz => le_of_lt (show a < _ from hz))
    exact ⟨V,hV,hQV,weakGradientOn_real_lipschitz hV hL⟩
  · exact ⟨∅,isOpen_empty,(not_nonempty_iff_eq_empty.mp hn).le,
      weakGradientOn_real_lipschitz isOpen_empty
        (LipschitzOnWith.of_dist_le_mul (K:=0) (by simp))⟩

end WP.V5.CuspOpening
