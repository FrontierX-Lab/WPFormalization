import Math.Analysis.SmoothPolygonArcFamily
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Topology.MetricSpace.Thickening

/-! Smooth polygon families with original initial velocities and relative tail gluing. -/

section

/-! A smooth convex rounding inherits the continued derivative
bounds of its literal nearby secants. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000

open Function Metric Set
open scoped ContDiff

namespace WP.Spectral.RelativeGeodesic

private theorem deriv_eq_on_nondegenerate_Icc
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : ℝ → E} {a b x : ℝ} (hab : a < b) (hx : x ∈ Icc a b)
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x)
    (he : EqOn f g (Icc a b)) : deriv f x = deriv g x :=
  UniqueDiffWithinAt.eq_deriv _ (uniqueDiffOn_Icc hab x hx)
    hf.hasDerivAt.hasDerivWithinAt (hg.hasDerivAt.hasDerivWithinAt.congr_of_mem he hx)


/-- Uniform control of old nearby secant velocities transfers to the
whole rounded curve, including at the original corner parameters. -/
theorem norm_rounded_polygon_velocity_sub_le_of_nearby_secants
    (t : ℕ → ℝ) (ht : StrictMono t) (n : ℕ) (hn : 0 < n) (w : ℕ → ℂ)
    (round : ℝ → ℝ) (hRound : ContDiff ℝ ∞ round) (hSlope : ∀ x, deriv round x ∈ Icc 0 1)
    (f : ℝ → ℂ) (hf : ContDiff ℝ ∞ f)
    {r d η : ℝ} (hr : 0 < r) (hSmall : 8*r < d)
    (hGap : ∀ i ≤ n, d ≤ t (i+1) - t i) (target : ℝ → ℂ) :
    let v (i : ℕ) := (t (i+1)-t i)⁻¹ • (w (i+1)-w i)
    let A (i : ℕ) (x : ℝ) := w i + (x-t i) • v i
    (∀ x ≤ t 1-r, f x = A 0 x) →
    (∀ x ≥ t n+r, f x = A n x) →
    (∀ i < n, EqOn f (A i) (Icc (t i+r) (t (i+1)-r))) →
    (∀ i < n, EqOn f (fun x => A i x+round (x-t (i+1)) • (v (i+1)-v i))
      (Icc (t (i+1)-r) (t (i+1)+r))) →
    (∀ i ≤ n, ∀ z ∈ Icc (t 0) (t (n+1)), z ∈ Icc (t i-r) (t (i+1)+r) → ‖v i-target z‖ ≤ η) →
    ∀ x ∈ Icc (t 0) (t (n+1)), ‖deriv f x-target x‖ ≤ η := by
  let v (i : ℕ) := (t (i + 1) - t i)⁻¹ • (w (i + 1) - w i)
  let A (i : ℕ) (x : ℝ) := w i + (x - t i) • v i
  let G (i : ℕ) (x : ℝ) := A i x + round (x - t (i + 1)) • (v (i + 1) - v i)
  dsimp only
  intro hLeft hRight hMiddle hCorner hIdeal x hx
  have hA (i : ℕ) (z : ℝ) : HasDerivAt (A i) (v i) z := by
    simpa only [A, id_eq, one_smul] using
      ((((hasDerivAt_id z).sub_const (t i)).smul_const (v i)).const_add (w i))
  have hG (i : ℕ) (z : ℝ) : HasDerivAt (G i)
      (v i + deriv round (z - t (i + 1)) • (v (i + 1) - v i)) z := by
    have hShift : HasDerivAt (fun u : ℝ => u - t (i + 1)) 1 z :=
      (hasDerivAt_id z).sub_const (t (i + 1))
    have hRound' : HasDerivAt (fun u : ℝ => round (u - t (i + 1))) (deriv round (z - t (i + 1))) z := by
      simpa only [Function.comp_def, one_smul] using
        ((hRound.differentiable (by simp) (z - t (i + 1))).hasDerivAt.scomp z hShift)
    exact (hA i z).add (hRound'.smul_const (v (i + 1) - v i))
  have hDerivBox (i : ℕ) {a b z : ℝ} (hab : a < b) (hz : z ∈ Icc a b)
      (he : EqOn f (A i) (Icc a b)) : deriv f z = v i := by
    rw [deriv_eq_on_nondegenerate_Icc hab hz
      (hf.differentiable (by simp) z) (hA i z).differentiableAt he, (hA i z).deriv]
  have hFirst (z : ℝ) (hz : t 0 ≤ z) (hz' : z ≤ t 1 - r) : deriv f z = v 0 :=
    hDerivBox 0 (show t 0 - 1 < t 1 - r by linarith [hGap 0 (Nat.zero_le _)])
      ⟨by linarith, hz'⟩ (fun _ hu => hLeft _ hu.2)
  have hLast (z : ℝ) (hz : t n + r ≤ z) (hz' : z ≤ t (n + 1)) : deriv f z = v n :=
    hDerivBox n (show t n + r < t (n + 1) + 1 by linarith [hGap n le_rfl])
      ⟨hz, by linarith⟩ (fun _ hu => hRight _ hu.1)
  have hStraight (i : ℕ) (hi : i ≤ n) (z : ℝ)
      (hz : z ∈ Icc (t i + r) (t (i + 1) - r)) : deriv f z = v i := by
    by_cases hh : i < n
    · exact hDerivBox i (by linarith [hGap i hi]) hz (hMiddle i hh)
    have he : i = n := by omega
    subst i
    exact hLast z hz.1 (by linarith [hz.2])
  have hCentral (i : ℕ) (hi : i < n) (z : ℝ)
      (hz : z ∈ Icc (t (i + 1) - r) (t (i + 1) + r)) :
      deriv f z = v i + deriv round (z - t (i + 1)) • (v (i + 1) - v i) := by
    rw [deriv_eq_on_nondegenerate_Icc (by linarith : t (i + 1) - r < t (i + 1) + r) hz
      (hf.differentiable (by simp) z) (hG i z).differentiableAt (hCorner i hi),
      (hG i z).deriv]
  have hEstimate (i : ℕ) (hi : i ≤ n) (hz : x ∈ Icc (t i+r) (t (i+1)-r)) :
      ‖deriv f x-target x‖ ≤ η := by
    rw [hStraight i hi x hz]
    exact hIdeal i hi x hx ⟨by linarith [hz.1],by linarith [hz.2]⟩
  have hNear : x-x < d/4 := by linarith
  rcases nearby_polygon_parameters_one_corner_or_side t ht n hn hr hSmall hGap hx hx le_rfl hNear with
    hBoth | hStart | hEnd | hSide
  · obtain ⟨i,hi,hWindow⟩ := hBoth
    have hW := hWindow (show x ∈ Icc x x from ⟨le_rfl,le_rfl⟩)
    by_cases h₀ : x ≤ t (i+1)-r
    · exact hEstimate i hi.le ⟨hW.1,h₀⟩
    by_cases h₁ : t (i+1)+r ≤ x
    · exact hEstimate (i+1) (by omega) ⟨h₁,hW.2⟩
    let k := deriv round (x-t (i+1))
    have hk := hSlope (x-t (i+1))
    have h₀' : t (i+1)-r ≤ x := le_of_not_ge h₀
    have h₁' : x ≤ t (i+1)+r := le_of_not_ge h₁
    have hB₀ : ‖v i-target x‖ ≤ η := hIdeal i hi.le x hx
      ⟨(sub_le_sub_right (ht (Nat.lt_succ_self i)).le _).trans h₀',h₁'⟩
    have hB₁ : ‖v (i+1)-target x‖ ≤ η := hIdeal (i+1) (by omega) x hx
      ⟨h₀',by linarith [h₁',ht (Nat.lt_succ_self (i+1))]⟩
    rw [hCentral i hi x ⟨h₀',h₁'⟩]
    change ‖v i+k • (v (i+1)-v i)-target x‖ ≤ η
    have he : v i+k • (v (i+1)-v i)-target x =
        (1-k) • (v i-target x)+k • (v (i+1)-target x) := by module
    rw [he]
    calc
      _ ≤ ‖(1-k) • (v i-target x)‖ + ‖k • (v (i+1)-target x)‖ := norm_add_le _ _
      _ ≤ (1-k)*η+k*η := by
        rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,
          abs_of_nonneg (sub_nonneg.mpr hk.2),abs_of_nonneg hk.1]
        exact add_le_add (mul_le_mul_of_nonneg_left hB₀ (sub_nonneg.mpr hk.2))
          (mul_le_mul_of_nonneg_left hB₁ hk.1)
      _ = η := by ring
  · rw [hFirst x hx.1 hStart]
    exact hIdeal 0 (Nat.zero_le _) x hx ⟨by linarith [hx.1],by linarith⟩
  · rw [hLast x hEnd hx.2]
    exact hIdeal n le_rfl x hx ⟨by linarith,by linarith [hx.2]⟩
  · obtain ⟨i,hi,hW⟩ := hSide
    exact hEstimate i hi.le (hW ⟨le_rfl,le_rfl⟩)


end WP.Spectral.RelativeGeodesic

end

section

/-! A compact family of genuine embedded polygon arcs has one jointly
smooth convex rounding through regular embedded arcs. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

open Function Metric Set
open scoped ContDiff

namespace WP.Spectral.RelativeGeodesic

/-- One choice of corner radius gives a regular embedded smoothing for
every member of a compact family, without restricting the turning
angles. Each fixed external affine germ is kept exactly. -/
theorem exists_smooth_regular_rounding_with_initial_velocity_control_preserving_linear_levels
    (t : ℕ → ℝ) (ht : StrictMono t) (n : ℕ) (hn : 0 < n)
    (w : ℕ → ℝ → ℂ) (hw : ∀ i, ContDiff ℝ ∞ (w i))
    (p : unitInterval → ℝ → ℂ)
    (hp : ∀ s : unitInterval, InjOn (p s) (Icc (t 0) (t (n + 1))))
    (hpCont : Continuous (fun q : unitInterval × Icc (t 0) (t (n + 1)) => p q.1 q.2))
    {d η η₀ : ℝ} (hd : 0 < d) (hη : 0 < η) (hGap : ∀ i ≤ n, d ≤ t (i + 1) - t i)
    (target : ℝ → ℂ) :
    let v (i : ℕ) (s : ℝ) := (t (i + 1) - t i)⁻¹ • (w (i + 1) s - w i s)
    let A (i : ℕ) (s x : ℝ) := w i s + (x - t i) • v i s
    (∀ i ≤ n, ∀ s : unitInterval, EqOn (p s) (A i s.val) (Icc (t i) (t (i + 1)))) →
    (∀ r > (0 : ℝ), 8*r < d → ∀ i ≤ n, ∀ x ∈ Icc (t 0) (t (n+1)),
      x ∈ Icc (t i-r) (t (i+1)+r) → ‖v i 0-target x‖ ≤ η₀) →
    ∃ r > (0 : ℝ), ∃ F : ℝ × ℝ → ℂ,
      8 * r < d ∧ ContDiff ℝ ∞ F ∧
      (∀ s : unitInterval, ∀ x ∈ Icc (t 0) (t (n + 1)), ‖F (s.val, x) - p s x‖ ≤ η) ∧
      (∀ s : unitInterval, InjOn (fun x => F (s.val, x)) (Icc (t 0) (t (n + 1)))) ∧
      (∀ s : unitInterval, ∀ x ∈ Icc (t 0) (t (n + 1)),
        deriv (fun z => F (s.val, z)) x ≠ 0) ∧
      (∀ x ∈ Icc (t 0) (t (n+1)), ‖deriv (fun z => F (0,z)) x-target x‖ ≤ η₀) ∧
      (∀ s x, x ≤ t 1 - r → F (s, x) = A 0 s x) ∧
      (∀ s x, t n + r ≤ x → F (s, x) = A n s x) ∧
      (∀ i < n, ∀ s x, x ∈ Icc (t i + r) (t (i + 1) - r) → F (s, x) = A i s x) ∧
      ∀ (s : ℝ) (L : ℂ →ₗ[ℝ] ℝ) (level : ℝ),
        (∀ i ≤ n+1, L (w i s) = level) → ∀ x ∈ Icc (t 0) (t (n+1)), L (F (s,x)) = level := by
  let v (i : ℕ) (s : ℝ) := (t (i + 1) - t i)⁻¹ • (w (i + 1) s - w i s)
  let A (i : ℕ) (s x : ℝ) := w i s + (x - t i) • v i s
  dsimp only
  intro hP hIdeal
  let J := Icc (t 0) (t (n + 1))
  let I := unitInterval
  let P (q : I × J) := p q.1 q.2
  have hPInj (s : I) : Injective (fun x : J => P (s, x)) := by
    intro x y he
    exact Subtype.ext (hp s x.prop y.prop he)
  obtain ⟨δ, hδ, hFar⟩ := exists_uniform_far_injectivity_of_approximation P hpCont hPInj
    (show 0 < d / 4 by positivity)
  have hv (i : ℕ) : ContDiff ℝ ∞ (v i) :=
    (show ContDiff ℝ ∞ (fun _ : ℝ => (t (i + 1) - t i)⁻¹) from contDiff_const).smul
      ((hw (i + 1)).sub (hw i))
  have hVBound (m : ℕ) : ∃ B ≥ (1 : ℝ),
      ∀ i < m, ∀ s : I, ‖v (i + 1) s.val - v i s.val‖ ≤ B := by
    induction m with
    | zero => exact ⟨1, le_rfl, fun _ hi => (Nat.not_lt_zero _ hi).elim⟩
    | succ m ih =>
      obtain ⟨B, hB, hOld⟩ := ih
      obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
        (((hv (m + 1)).sub (hv m)).continuous.continuousOn)
      refine ⟨max B C, hB.trans (le_max_left _ _), fun i hi s => ?_⟩
      by_cases he : i = m
      · subst i
        exact (hC _ s.prop).trans (le_max_right _ _)
      exact (hOld i (by omega) s).trans (le_max_left _ _)
  obtain ⟨B, hB, hVel⟩ := hVBound n
  have hB' : 0 < B := zero_lt_one.trans_le hB
  let τ := min η δ
  let r := min (d / 16) (τ / (3 * B))
  have hr : 0 < r := lt_min (by positivity) (div_pos (lt_min hη hδ) (by positivity))
  have hr₀ : r ≤ d / 16 := min_le_left _ _
  have hrSmall : 8 * r < d := by linarith
  have hGap' (i : ℕ) (hi : i < n) : 2 * r < t (i + 1) - t i := by linarith [hGap i hi.le]
  have hrB₀ : r ≤ τ / (3 * B) := min_le_right _ _
  have hrB : 3 * r * B ≤ τ := by
    linarith [(le_div_iff₀ (show 0 < 3 * B by positivity)).mp hrB₀]
  obtain ⟨round, F, hF, hRound, hRoundL, _, hSlope, hLeft, hRight, hMiddle, hCorner⟩ :=
    exists_joint_smooth_convex_rounding_of_moving_secants t ht w hw n r hr hGap'
  have hClose (s : I) (x : ℝ) (hx : x ∈ J) : ‖F (s.val, x) - p s x‖ ≤ τ := by
    exact (norm_sub_le_of_polygon_convex_rounding t ht n hn (fun i => w i s.val)
      round hRound hSlope (p s) (fun z => F (s.val, z)) hr hrSmall hB'.le hGap
      (hRoundL _ le_rfl) (fun i hi => hVel i hi s) (fun i hi => hP i hi s)
      (hLeft s.val) (hRight s.val) (fun i hi z hz => hMiddle i hi s.val z hz)
      (fun i hi z hz => hCorner i hi s.val z hz) x hx).trans hrB
  let Q (q : I × J) := F (q.1.val, q.2.val)
  have hBound : ∀ q : I × J, dist (Q q) (P q) ≤ δ := by
    intro q
    exact (dist_eq_norm (Q q) (P q)).trans_le
      ((hClose q.1 q.2 q.2.prop).trans (min_le_right _ _))
  have hNear (s : I) (x y : ℝ) (hx : x ∈ J) (hy : y ∈ J) (hxy : x ≤ y) (hδ' : y - x < d / 4) :
      ∃ L : ℂ →L[ℝ] ℝ, ∀ z ∈ Icc x y, 0 < L (deriv (fun u => F (s.val, u)) z) := by
    exact exists_positive_projection_between_nearby_rounded_secant_parameters t ht n hn (fun i => w i s.val)
      round hRound hSlope (p s) (fun z => F (s.val, z))
      (hF.comp (contDiff_const.prodMk contDiff_id)) (hp s) hr hrSmall hGap
      (fun i hi => hP i hi s) (hLeft s.val) (hRight s.val)
      (fun i hi z hz => hMiddle i hi s.val z hz) (fun i hi z hz => hCorner i hi s.val z hz)
      x hx y hy hxy hδ'
  have hOrder (s : I) (x y : ℝ) (hx : x ∈ J) (hy : y ∈ J) (hxy : x < y) :
      F (s.val, x) ≠ F (s.val, y) := by
    by_cases hD : d / 4 ≤ y - x
    · let xx : J := ⟨x, hx⟩
      let yy : J := ⟨y, hy⟩
      have hD' : d / 4 ≤ dist xx yy := by
        change d / 4 ≤ dist x y
        rw [dist_comm x y, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hxy.le)]
        exact hD
      exact hFar Q hBound s xx yy hD'
    obtain ⟨L, hL⟩ := hNear s x y hx hy hxy.le (lt_of_not_ge hD)
    let R (u : ℝ) := F (s.val, u)
    have hr' : ContDiff ℝ ∞ R := hF.comp (contDiff_const.prodMk contDiff_id)
    have hMono : StrictMonoOn (L ∘ R) (Icc x y) := by
      apply strictMonoOn_of_deriv_pos (convex_Icc _ _) (L.continuous.comp hr'.continuous).continuousOn
      intro z hz
      have hz' := (L.hasFDerivAt.comp_hasDerivAt z (hr'.differentiable (by simp) z).hasDerivAt).deriv
      rw [hz']
      exact hL z (interior_subset hz)
    intro he
    exact (hMono ⟨le_rfl, hxy.le⟩ ⟨hxy.le, le_rfl⟩ hxy).ne (congrArg L he)
  have hNearInitial :
      ∀ x ∈ J, ‖deriv (fun z => F (0,z)) x-target x‖ ≤ η₀ := by
    exact norm_rounded_polygon_velocity_sub_le_of_nearby_secants
      t ht n hn (fun i => w i 0) round hRound hSlope (fun z => F (0,z))
        (hF.comp (contDiff_const.prodMk contDiff_id))
        hr hrSmall hGap target (hLeft 0) (hRight 0) (fun i hi x hx => hMiddle i hi 0 x hx)
        (fun i hi x hx => hCorner i hi 0 x hx) (hIdeal r hr hrSmall)
  refine ⟨r, hr, F, hrSmall, hF, fun s x hx => (hClose s x hx).trans (min_le_left _ _), ?_, ?_,
    hNearInitial, hLeft, hRight, hMiddle, ?_⟩
  · intro s x hx y hy he
    rcases lt_trichotomy x y with hl | hh | hg
    · exact (hOrder s x y hx hy hl he).elim
    · exact hh
    · exact (hOrder s y x hy hx hg he.symm).elim
  · intro s x hx he
    obtain ⟨L, hL⟩ := hNear s x x hx hx le_rfl (by rw [sub_self]; positivity)
    have h := hL x ⟨le_rfl, le_rfl⟩
    rw [he, map_zero] at h
    exact (lt_irrefl _ h).elim

  · intro s L level hLevel
    exact rounded_polygon_eq_linear_level_of_vertices t ht n hn (fun i => w i s) (fun x => F (s,x)) round L level
      hr hrSmall hGap hLevel (hLeft s) (hRight s) (fun i hi x hx => hMiddle i hi s x hx)
      (fun i hi x hx => hCorner i hi s x hx)

/-- Smooth the original polygon family with the chosen initial velocity error. -/
theorem exists_smooth_regular_rounding_with_initial_velocity_control
    (t : ℕ → ℝ) (ht : StrictMono t) (n : ℕ) (hn : 0 < n)
    (w : ℕ → ℝ → ℂ) (hw : ∀ i, ContDiff ℝ ∞ (w i))
    (p : unitInterval → ℝ → ℂ)
    (hp : ∀ s : unitInterval, InjOn (p s) (Icc (t 0) (t (n + 1))))
    (hpCont : Continuous (fun q : unitInterval × Icc (t 0) (t (n + 1)) => p q.1 q.2))
    {d η η₀ : ℝ} (hd : 0 < d) (hη : 0 < η) (hGap : ∀ i ≤ n, d ≤ t (i + 1) - t i)
    (target : ℝ → ℂ) :
    let v (i : ℕ) (s : ℝ) := (t (i + 1) - t i)⁻¹ • (w (i + 1) s - w i s)
    let A (i : ℕ) (s x : ℝ) := w i s + (x - t i) • v i s
    (∀ i ≤ n, ∀ s : unitInterval, EqOn (p s) (A i s.val) (Icc (t i) (t (i + 1)))) →
    (∀ r > (0 : ℝ), 8*r < d → ∀ i ≤ n, ∀ x ∈ Icc (t 0) (t (n+1)),
      x ∈ Icc (t i-r) (t (i+1)+r) → ‖v i 0-target x‖ ≤ η₀) →
    ∃ r > (0 : ℝ), ∃ F : ℝ × ℝ → ℂ,
      8 * r < d ∧ ContDiff ℝ ∞ F ∧
      (∀ s : unitInterval, ∀ x ∈ Icc (t 0) (t (n + 1)), ‖F (s.val, x) - p s x‖ ≤ η) ∧
      (∀ s : unitInterval, InjOn (fun x => F (s.val, x)) (Icc (t 0) (t (n + 1)))) ∧
      (∀ s : unitInterval, ∀ x ∈ Icc (t 0) (t (n + 1)),
        deriv (fun z => F (s.val, z)) x ≠ 0) ∧
      (∀ x ∈ Icc (t 0) (t (n+1)), ‖deriv (fun z => F (0,z)) x-target x‖ ≤ η₀) ∧
      (∀ s x, x ≤ t 1 - r → F (s, x) = A 0 s x) ∧
      (∀ s x, t n + r ≤ x → F (s, x) = A n s x) ∧
      ∀ i < n, ∀ s x, x ∈ Icc (t i + r) (t (i + 1) - r) → F (s, x) = A i s x := by
  dsimp only
  intro hP hVel
  obtain ⟨r,hr,F,hrD,hF,hClose,hSimple,hReg,hVC,hLeft,hRight,hMiddle,_⟩ :=
    exists_smooth_regular_rounding_with_initial_velocity_control_preserving_linear_levels t ht n hn w hw p hp hpCont hd hη hGap target hP hVel
  exact ⟨r,hr,F,hrD,hF,hClose,hSimple,hReg,hVC,hLeft,hRight,hMiddle⟩


end WP.Spectral.RelativeGeodesic

end

section

/-! A finite safe literal vertex schedule has one smooth rounding
with original initial velocities and fixed exterior affine tails. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000

open Function Metric Set
open scoped ContDiff

namespace WP.Spectral.RelativeGeodesic

/-- Round a finite safe affine vertex track with exact tail germs.
The first rounded arc preserves the original C1 control, and the last
one remains inside its specified open terminal region. -/
theorem exists_smooth_vertex_track_with_initial_velocity_preserving_terminal_level
    (t : ℕ → ℝ) (ht : StrictMono t) (n : ℕ) (hn : 0 < n)
    (W : ℕ → ℕ → ℂ) (m : ℕ) (hm : 0 < m)
    {d η η₀ : ℝ} (hd : 0 < d) (hη : 0 < η) (hGap : ∀ i ≤ n, d ≤ t (i+1)-t i)
    (hTail : ∀ j ∈ ({0,1,n,n+1} : Set ℕ), ∀ i ≤ m, W i j=W 0 j)
    (U Uend : Set ℂ) (hU : IsOpen U) (hUend : IsOpen Uend)
    (first last : ℝ → ℂ) (hlast : Continuous last)
    (hEnd : MapsTo last (Icc (t 0) (t (n+1))) Uend)
    (target : ℝ → ℂ) :
    let J := Icc (t 0) (t (n+1))
    let a (w : ℕ → ℂ) (j : ℕ) (x : ℝ) :=
      w j+(x-t j) • ((t (j+1)-t j)⁻¹ • (w (j+1)-w j))
    (∀ j ≤ n, EqOn first (a (W 0) j) (Icc (t j) (t (j+1)))) →
    (∀ j ≤ n, EqOn last (a (W m) j) (Icc (t j) (t (j+1)))) →
    (∀ i < m, ∀ s ∈ Icc (0 : ℝ) 1,
      ∃ p : ℝ → ℂ, InjOn p J ∧ MapsTo p J U ∧
        ∀ j ≤ n, EqOn p (a (fun k => W i k+s • (W (i+1) k-W i k)) j)
          (Icc (t j) (t (j+1)))) →
    (∀ r > (0 : ℝ), 8*r<d → ∀ i ≤ n, ∀ x ∈ J, x ∈ Icc (t i-r) (t (i+1)+r) →
      ‖(t (i+1)-t i)⁻¹ • (W 0 (i+1)-W 0 i)-target x‖ ≤ η₀) →
    ∃ r > (0 : ℝ), ∃ F : ℝ×ℝ → ℂ, 8*r<d ∧ ContDiff ℝ ∞ F ∧
      (∀ x ∈ J, ‖F (0,x)-first x‖ ≤ η ∧ ‖deriv (fun y => F (0,y)) x-target x‖ ≤ η₀) ∧
      (∀ s : unitInterval, InjOn (fun x => F (s.val,x)) J ∧ MapsTo (fun x => F (s.val,x)) J U ∧
        ∀ x ∈ J, deriv (fun y => F (s.val,y)) x ≠ 0) ∧
      MapsTo (fun x => F (1,x)) J Uend ∧
      F (0,t 0)=first (t 0) ∧ F (0,t (n+1))=first (t (n+1)) ∧
      (∀ s x, x ≤ t 1-r → F (s,x)=F (0,x)) ∧
      (∀ s x, t n+r ≤ x → F (s,x)=F (0,x)) ∧
      ∀ (L : ℂ →ₗ[ℝ] ℝ) (level : ℝ), (∀ j ≤ n+1, L (W m j) = level) →
        ∀ x ∈ J, L (F (1,x)) = level := by
  let J := Icc (t 0) (t (n+1))
  let a (w : ℕ → ℂ) (j : ℕ) (x : ℝ) :=
    w j+(x-t j) • ((t (j+1)-t j)⁻¹ • (w (j+1)-w j))
  dsimp only
  intro hFirst hLast hStage hVel
  obtain ⟨v,hv,hZero,hFinal,hStep,hConstant⟩ := exists_smooth_finite_vertex_schedule W m
  let w (i : ℕ) (s : ℝ) := v i ((m : ℝ)*s)
  have hw (i : ℕ) : ContDiff ℝ ∞ (w i) := (hv i).comp (contDiff_const.mul contDiff_id)
  obtain ⟨P,hP,_,_,hPoly⟩ := exists_continuous_parametric_polyline t ht w (fun i => (hw i).continuous) n
  let Q (s : unitInterval) (x : ℝ) := P (s.val,x)
  have hQCont : Continuous (fun q : unitInterval × J => Q q.1 q.2) :=
    hP.comp ((continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd))
  have hQSafe (s : unitInterval) : InjOn (Q s) J ∧ MapsTo (Q s) J U := by
    let r := (m : ℝ)*s.val
    have hr : r ∈ Icc (0 : ℝ) m :=
      ⟨mul_nonneg (Nat.cast_nonneg _) s.prop.1,
        mul_le_of_le_one_right (Nat.cast_nonneg _) s.prop.2⟩
    have hr' : r ∈ Icc (↑(0 : ℕ) : ℝ) m := by simpa only [Nat.cast_zero] using hr
    obtain ⟨i,hi,hs⟩ := exists_cell_of_finite_parameter_partition (fun i : ℕ => (i : ℝ)) m hm r hr'
    have hs' : r ∈ Icc (i : ℝ) ((i : ℝ)+1) := by simpa only [Nat.cast_succ] using hs
    let τ := Real.smoothTransition (r-i)
    obtain ⟨p,hp,hpIn,hpCell⟩ := hStage i hi τ
      ⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩
    have hVertex (j : ℕ) : w j s.val = W i j+τ • (W (i+1) j-W i j) := hStep i hi j r hs'
    have hEq : EqOn (Q s) p J := by
      intro x hx
      obtain ⟨j,hj,hx'⟩ := exists_cell_of_finite_parameter_partition t (n+1) (by omega) x hx
      change P (s.val,x)=p x
      have hN : j≤n := by omega
      rw [hPoly j hN s.val x hx',hpCell j hN hx']
      dsimp only
      rw [hVertex j,hVertex (j+1)]
    exact ⟨hp.congr hEq.symm,hpIn.congr hEq.symm⟩
  have hw₀ (j : ℕ) : w j 0=W 0 j := hZero j _ (by simp)
  have hw₁ (j : ℕ) : w j 1=W m j := hFinal j _ (by simp)
  have hInitial (x : ℝ) (hx : x ∈ J) : Q 0 x=first x := by
    obtain ⟨j,hj,hx'⟩ := exists_cell_of_finite_parameter_partition t (n+1) (by omega) x hx
    change P (0,x)=first x
    rw [hPoly j (by omega) 0 x hx',hFirst j (by omega) hx']
    dsimp only
    rw [hw₀ j,hw₀ (j+1)]
  have hTerminal (x : ℝ) (hx : x ∈ J) : Q 1 x=last x := by
    obtain ⟨j,hj,hx'⟩ := exists_cell_of_finite_parameter_partition t (n+1) (by omega) x hx
    change P (1,x)=last x
    rw [hPoly j (by omega) 1 x hx',hLast j (by omega) hx']
    dsimp only
    rw [hw₁ j,hw₁ (j+1)]
  let S := range (fun p : unitInterval × J => Q p.1 p.2)
  have hCompact : IsCompact S := isCompact_range hQCont
  have hSU : S ⊆ U := by
    rintro _ ⟨⟨s,x⟩,rfl⟩
    exact (hQSafe s).2 x.prop
  obtain ⟨ε,hε,hThick⟩ := hCompact.exists_thickening_subset_open hU hSU
  obtain ⟨ε',hε',hThick'⟩ := (isCompact_Icc.image hlast).exists_thickening_subset_open
    hUend (mapsTo_iff_image_subset.mp hEnd)
  let tol := min η (min (ε/2) (ε'/2))
  have hTol : 0<tol := lt_min hη (lt_min (half_pos hε) (half_pos hε'))
  have hTol₁ : tol<ε := ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (half_lt_self hε)
  have hTol₂ : tol<ε' := ((min_le_right _ _).trans (min_le_right _ _)).trans_lt (half_lt_self hε')
  obtain ⟨r,hr,F,hRange,hF,hClose,hSimple,hReg,hVC,hLeft,hRight,_,hLevel⟩ :=
    exists_smooth_regular_rounding_with_initial_velocity_control_preserving_linear_levels
      t ht n hn w hw Q (fun s => (hQSafe s).1) hQCont hd hTol hGap target
      (fun j hj s _ hx => hPoly j hj s.val _ hx)
      (fun r hr hR j hj x hx hx' => by
        change ‖(t (j+1)-t j)⁻¹ • (w (j+1) 0-w j 0)-target x‖ ≤ η₀
        rw [hw₀ j,hw₀ (j+1)]
        exact hVel r hr hR j hj x hx hx')
  have hA : t 0 ≤ t 1-r := by linarith [hGap 0 (Nat.zero_le _)]
  have hB : t n+r ≤ t (n+1) := by linarith [hGap n le_rfl]
  have hF0 : F (0,t 0)=first (t 0) := by
    rw [hLeft 0 _ hA,←hInitial _ ⟨le_rfl,(ht (by omega : 0 < n+1)).le⟩]
    change _=P (0,t 0)
    exact (hPoly 0 (Nat.zero_le _) 0 _ ⟨le_rfl,(ht Nat.zero_lt_one).le⟩).symm
  have hF1 : F (0,t (n+1))=first (t (n+1)) := by
    rw [hRight 0 _ hB,←hInitial _ ⟨(ht (by omega : 0 < n+1)).le,le_rfl⟩]
    change _=P (0,t (n+1))
    exact (hPoly n le_rfl 0 _ ⟨(ht (Nat.lt_succ_self _)).le,le_rfl⟩).symm
  refine ⟨r,hr,F,hRange,hF,?_,?_,?_,hF0,hF1,?_,?_,?_⟩
  · intro x hx
    have h := hClose 0 x hx
    rw [hInitial x hx] at h
    exact ⟨h.trans (min_le_left _ _),hVC x hx⟩
  · intro s
    refine ⟨hSimple s,?_,hReg s⟩
    intro x hx
    have hTrack : Q s x ∈ S := ⟨(s,⟨x,hx⟩),rfl⟩
    apply hThick (ball_subset_thickening hTrack ε ?_)
    rw [mem_ball,dist_eq_norm]
    exact (hClose s x hx).trans_lt hTol₁
  · intro x hx
    apply hThick' (ball_subset_thickening (mem_image_of_mem last hx) ε' ?_)
    rw [mem_ball,dist_eq_norm,←hTerminal x hx]
    exact (hClose 1 x hx).trans_lt hTol₂
  · intro s x hx
    rw [hLeft s x hx,hLeft 0 x hx]
    have h₀ := hConstant 0 (hTail 0 (by simp))
    have h₁ := hConstant 1 (hTail 1 (by simp))
    change w 0 s+(x-t 0) • ((t 1-t 0)⁻¹ • (w 1 s-w 0 s)) = _
    dsimp only [w]
    rw [h₀,h₁,h₀,h₁]
  · intro s x hx
    rw [hRight s x hx,hRight 0 x hx]
    have h₀ := hConstant n (hTail n (by simp))
    have h₁ := hConstant (n+1) (hTail (n+1) (by simp))
    dsimp only [w]
    rw [h₀,h₁,h₀,h₁]

  · intro L level hTerminalLevel
    exact hLevel 1 L level (fun i hi => by rw [hw₁]; exact hTerminalLevel i hi)

/-- Keep the initial written vertices and derivative estimate of the rounded track. -/
theorem exists_smooth_vertex_track_with_initial_velocity
    (t : ℕ → ℝ) (ht : StrictMono t) (n : ℕ) (hn : 0 < n)
    (W : ℕ → ℕ → ℂ) (m : ℕ) (hm : 0 < m)
    {d η η₀ : ℝ} (hd : 0 < d) (hη : 0 < η) (hGap : ∀ i ≤ n, d ≤ t (i+1)-t i)
    (hTail : ∀ j ∈ ({0,1,n,n+1} : Set ℕ), ∀ i ≤ m, W i j=W 0 j)
    (U Uend : Set ℂ) (hU : IsOpen U) (hUend : IsOpen Uend)
    (first last : ℝ → ℂ) (hlast : Continuous last)
    (hEnd : MapsTo last (Icc (t 0) (t (n+1))) Uend)
    (target : ℝ → ℂ) :
    let J := Icc (t 0) (t (n+1))
    let a (w : ℕ → ℂ) (j : ℕ) (x : ℝ) :=
      w j+(x-t j) • ((t (j+1)-t j)⁻¹ • (w (j+1)-w j))
    (∀ j ≤ n, EqOn first (a (W 0) j) (Icc (t j) (t (j+1)))) →
    (∀ j ≤ n, EqOn last (a (W m) j) (Icc (t j) (t (j+1)))) →
    (∀ i < m, ∀ s ∈ Icc (0 : ℝ) 1,
      ∃ p : ℝ → ℂ, InjOn p J ∧ MapsTo p J U ∧
        ∀ j ≤ n, EqOn p (a (fun k => W i k+s • (W (i+1) k-W i k)) j)
          (Icc (t j) (t (j+1)))) →
    (∀ r > (0 : ℝ), 8*r<d → ∀ i ≤ n, ∀ x ∈ J, x ∈ Icc (t i-r) (t (i+1)+r) →
      ‖(t (i+1)-t i)⁻¹ • (W 0 (i+1)-W 0 i)-target x‖ ≤ η₀) →
    ∃ r > (0 : ℝ), ∃ F : ℝ×ℝ → ℂ, 8*r<d ∧ ContDiff ℝ ∞ F ∧
      (∀ x ∈ J, ‖F (0,x)-first x‖ ≤ η ∧ ‖deriv (fun y => F (0,y)) x-target x‖ ≤ η₀) ∧
      (∀ s : unitInterval, InjOn (fun x => F (s.val,x)) J ∧ MapsTo (fun x => F (s.val,x)) J U ∧
        ∀ x ∈ J, deriv (fun y => F (s.val,y)) x ≠ 0) ∧
      MapsTo (fun x => F (1,x)) J Uend ∧
      F (0,t 0)=first (t 0) ∧ F (0,t (n+1))=first (t (n+1)) ∧
      (∀ s x, x ≤ t 1-r → F (s,x)=F (0,x)) ∧
      ∀ s x, t n+r ≤ x → F (s,x)=F (0,x) := by
  dsimp only
  intro hFirst hLast hStage hVel
  obtain ⟨r,hr,F,hrD,hF,hNear,hSafe,hEnd',hLeft,hRight,hTailA,hTailB,_⟩ :=
    exists_smooth_vertex_track_with_initial_velocity_preserving_terminal_level t ht n hn W m hm hd hη hGap hTail U Uend hU hUend first last hlast hEnd target
      hFirst hLast hStage hVel
  exact ⟨r,hr,F,hrD,hF,hNear,hSafe,hEnd',hLeft,hRight,hTailA,hTailB⟩


end WP.Spectral.RelativeGeodesic

end

section

/-! Glue a rounded tail to the original endpoint without a derivative
cost increasing as the gluing interval is shortened. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000

open Function Set
open scoped ContDiff Topology

namespace WP.Spectral.RelativeGeodesic

/-- The normalized smooth transition has a uniform bound on its true
real derivative. -/
theorem exists_uniform_smooth_transition_derivative_bound :
    ∃ K ≥ (0 : ℝ), ∀ x, ‖deriv Real.smoothTransition x‖ ≤ K := by
  have hD : Continuous (deriv Real.smoothTransition) :=
    (Real.smoothTransition.contDiff.of_le (show (1 : ℕ∞ω) ≤ ∞ by simp)).continuous_deriv_one
  obtain ⟨B,hB⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn hD.continuousOn
  refine ⟨max 0 B,le_max_left _ _,?_⟩
  intro x
  by_cases hx : x∈Icc (0 : ℝ) 1
  · exact (hB x hx).trans (le_max_right _ _)
  have hZero : deriv Real.smoothTransition x = 0 := by
    by_cases h : x < 0
    · have he : Real.smoothTransition =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
        filter_upwards [Iio_mem_nhds h] with y hy
        exact Real.smoothTransition.zero_of_nonpos hy.le
      rw [Filter.EventuallyEq.deriv_eq he,deriv_const]
    have h' : 1 < x := lt_of_not_ge (fun he => hx ⟨le_of_not_gt h,he⟩)
    have he : Real.smoothTransition =ᶠ[𝓝 x] fun _ => (1 : ℝ) := by
      filter_upwards [Ioi_mem_nhds h'] with y hy
      exact Real.smoothTransition.one_of_one_le hy.le
    rw [Filter.EventuallyEq.deriv_eq he,deriv_const]
  rw [hZero,norm_zero]
  exact le_max_left _ _

/-- With coincident endpoint values, blending the rounded tail to the
original one multiplies its C1 error only by a universal constant,
independent of the selected positive tail width. -/
theorem norm_deriv_left_tail_blend_sub_le
    (K : ℝ) (hK : 0 ≤ K) (hBound : ∀ x, ‖deriv Real.smoothTransition x‖ ≤ K)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f g : ℝ → E) (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    {a w η : ℝ} (hw : 0 < w) (hη : 0 ≤ η) (he : f a = g a)
    (hNear : ∀ x ∈ Icc a (a+w), ‖deriv f x-deriv g x‖ ≤ η) :
    let ψ (x : ℝ) := Real.smoothTransition ((x-a)/w)
    let Q (x : ℝ) := f x+ψ x • (g x-f x)
    ContDiff ℝ ∞ Q ∧ (∀ x ≤ a, Q x=f x) ∧ (∀ x ≥ a+w, Q x=g x) ∧
      ∀ x ∈ Icc a (a+w), ‖Q x-g x‖ ≤ w*η ∧ ‖deriv Q x-deriv g x‖ ≤ (K+1)*η := by
  let ψ (x : ℝ) := Real.smoothTransition ((x-a)/w)
  let Q (x : ℝ) := f x+ψ x • (g x-f x)
  have hψ : ContDiff ℝ ∞ ψ := Real.smoothTransition.contDiff.comp
    ((contDiff_id.sub contDiff_const).div_const _)
  have hQ : ContDiff ℝ ∞ Q := hf.add (hψ.smul (hg.sub hf))
  have hψL (x : ℝ) (hx : x≤a) : ψ x=0 :=
    Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx) hw.le)
  have hψR (x : ℝ) (hx : a+w≤x) : ψ x=1 :=
    Real.smoothTransition.one_of_one_le ((le_div_iff₀ hw).mpr (by linarith))
  have hψ' (x : ℝ) : ‖deriv ψ x‖ ≤ K/w := by
    have hD : HasDerivAt (fun x : ℝ => (x-a)/w) (1/w) x :=
      ((hasDerivAt_id x).sub_const a).div_const w
    have hSmooth : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
    have h := (hSmooth.differentiable (by simp) ((x-a)/w)).hasDerivAt.scomp x hD
    have h' : HasDerivAt ψ ((1/w)*deriv Real.smoothTransition ((x-a)/w)) x := by
      simpa only [smul_eq_mul,mul_comm,Function.comp_def] using h
    rw [h'.deriv,norm_mul,Real.norm_eq_abs (1/w),abs_of_pos (one_div_pos.mpr hw)]
    simpa only [one_div,div_eq_inv_mul,mul_one] using mul_le_mul_of_nonneg_left (hBound ((x-a)/w)) (inv_nonneg.mpr hw.le)
  have hDiff (x : ℝ) (hx : x ∈ Icc a (a+w)) : ‖f x-g x‖ ≤ w*η := by
    let R (x : ℝ) := f x-g x
    have hR (x : ℝ) : HasDerivAt R (deriv f x-deriv g x) x :=
      ((hf.differentiable (by simp) x).hasDerivAt).sub ((hg.differentiable (by simp) x).hasDerivAt)
    have hB := norm_image_sub_le_of_norm_deriv_le_segment'
      (fun z _ => (hR z).hasDerivWithinAt)
      (fun z hz => hNear z ⟨hz.1,hz.2.le.trans hx.2⟩) x ⟨hx.1,le_rfl⟩
    have hZ : R a=0 := sub_eq_zero.mpr he
    rw [hZ,sub_zero] at hB
    exact hB.trans (by nlinarith [mul_le_mul_of_nonneg_left (show x-a≤w by linarith [hx.2]) hη])
  refine ⟨hQ,?_,?_,?_⟩
  · intro x hx
    change f x+ψ x • (g x-f x)=f x
    rw [hψL x hx,zero_smul,add_zero]
  · intro x hx
    change f x+ψ x • (g x-f x)=g x
    rw [hψR x hx,one_smul,add_comm,sub_add_cancel]
  · intro x hx
    have hψ₀ : 0≤ψ x := Real.smoothTransition.nonneg _
    have hψ₁ : ψ x≤1 := Real.smoothTransition.le_one _
    have hNorm : ‖1-ψ x‖ ≤ 1 := by rw [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hψ₁)]; linarith
    have hPos : Q x-g x = (1-ψ x) • (f x-g x) := by
      dsimp only [Q]
      module
    have hD : HasDerivAt Q
        (deriv f x+(ψ x • (deriv g x-deriv f x)+deriv ψ x • (g x-f x))) x :=
      ((hf.differentiable (by simp) x).hasDerivAt).add
        (((hψ.differentiable (by simp) x).hasDerivAt).smul
          (((hg.differentiable (by simp) x).hasDerivAt).sub ((hf.differentiable (by simp) x).hasDerivAt)))
    refine ⟨?_,?_⟩
    · rw [hPos,norm_smul]
      calc
        _ ≤ 1*(w*η) := mul_le_mul hNorm (hDiff x hx) (norm_nonneg _) zero_le_one
        _ = w*η := one_mul _
    have hDe : deriv Q x-deriv g x =
        (1-ψ x) • (deriv f x-deriv g x)+deriv ψ x • (g x-f x) := by
      rw [hD.deriv]
      module
    rw [hDe]
    calc
      _ ≤ ‖(1-ψ x) • (deriv f x-deriv g x)‖ + ‖deriv ψ x • (g x-f x)‖ := norm_add_le _ _
      _ ≤ 1*η+(K/w)*(w*η) := by
        rw [norm_smul,norm_smul,norm_sub_rev (g x) (f x)]
        exact add_le_add (mul_le_mul hNorm (hNear x hx) (norm_nonneg _) zero_le_one)
          (mul_le_mul (hψ' x) (hDiff x hx) (norm_nonneg _) (div_nonneg hK hw.le))
      _ = (K+1)*η := by field_simp; ring


end WP.Spectral.RelativeGeodesic

end

section

/-! The right original endpoint has the same uniform tail gluing
estimate by exact reflection of the parameter. -/

noncomputable section
set_option autoImplicit false

open Function Set
open scoped ContDiff

namespace WP.Spectral.RelativeGeodesic

theorem norm_deriv_right_tail_blend_sub_le
    (K : ℝ) (hK : 0 ≤ K) (hBound : ∀ x, ‖deriv Real.smoothTransition x‖ ≤ K)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f g : ℝ → E) (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    {b w η : ℝ} (hw : 0 < w) (hη : 0 ≤ η) (he : f b = g b)
    (hNear : ∀ x ∈ Icc (b-w) b, ‖deriv f x-deriv g x‖ ≤ η) :
    let ψ (x : ℝ) := Real.smoothTransition ((b-x)/w)
    let Q (x : ℝ) := f x+ψ x • (g x-f x)
    ContDiff ℝ ∞ Q ∧ (∀ x ≥ b, Q x=f x) ∧ (∀ x ≤ b-w, Q x=g x) ∧
      ∀ x ∈ Icc (b-w) b, ‖Q x-g x‖ ≤ w*η ∧ ‖deriv Q x-deriv g x‖ ≤ (K+1)*η := by
  let F (x : ℝ) := f (-x)
  let G (x : ℝ) := g (-x)
  have hF : ContDiff ℝ ∞ F := hf.comp contDiff_neg
  have hG : ContDiff ℝ ∞ G := hg.comp contDiff_neg
  have hFG : F (-b)=G (-b) := by simpa [F,G] using he
  have hV (x : ℝ) (hx : x ∈ Icc (-b) (-b+w)) : ‖deriv F x-deriv G x‖ ≤ η := by
    have hx' : -x ∈ Icc (b-w) b := ⟨by linarith [hx.2],by linarith [hx.1]⟩
    rw [show deriv F x= -deriv f (-x) from deriv_comp_neg f x,
      show deriv G x= -deriv g (-x) from deriv_comp_neg g x,neg_sub_neg,norm_sub_rev]
    exact hNear _ hx'
  obtain ⟨hC,hLeft,hRight,hErr⟩ := norm_deriv_left_tail_blend_sub_le K hK hBound F G hF hG hw hη hFG hV
  let P (x : ℝ) := F x+Real.smoothTransition ((x-(-b))/w) • (G x-F x)
  let Q (x : ℝ) := f x+Real.smoothTransition ((b-x)/w) • (g x-f x)
  have hQ : Q = fun x => P (-x) := by
    funext x
    simp [Q,P,F,G,sub_eq_add_neg,add_comm]
  change ContDiff ℝ ∞ Q ∧ (∀ x ≥ b, Q x=f x) ∧ (∀ x ≤ b-w, Q x=g x) ∧
    ∀ x ∈ Icc (b-w) b, ‖Q x-g x‖ ≤ w*η ∧ ‖deriv Q x-deriv g x‖ ≤ (K+1)*η
  rw [hQ]
  refine ⟨hC.comp contDiff_neg,?_,?_,?_⟩
  · intro x hx
    exact (hLeft (-x) (by linarith)).trans (show F (-x)=f x by simp only [F,neg_neg])
  · intro x hx
    exact (hRight (-x) (by linarith)).trans (show G (-x)=g x by simp only [G,neg_neg])
  · intro x hx
    obtain ⟨h₀,h₁⟩ := hErr (-x) ⟨by linarith [hx.2],by linarith [hx.1]⟩
    rw [deriv_comp_neg]
    have hG' : deriv G (-x) = -deriv g x := by simpa only [G,neg_neg] using deriv_comp_neg g (-x)
    change ‖P (-x)-G (-x)‖≤w*η at h₀
    rw [show G (-x)=g x by simp only [G,neg_neg]] at h₀
    refine ⟨h₀,?_⟩
    rw [show -deriv P (-x)-deriv g x = -(deriv P (-x)-deriv G (-x)) by rw [hG']; abel,norm_neg]
    exact h₁


end WP.Spectral.RelativeGeodesic

end

section

/-! A fixed real linear coordinate detects the original regular
direction near an endpoint and survives sufficiently small C1 errors. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000

open Metric Set
open scoped ContDiff Topology

namespace WP.Spectral.RelativeGeodesic

theorem exists_robust_positive_original_endpoint_velocity
    (f : ℝ → ℂ) (hf : ContDiff ℝ ∞ f) (x₀ : ℝ) (hReg : deriv f x₀ ≠ 0) :
    ∃ (L : ℂ →L[ℝ] ℝ) (δ ε : ℝ), 0 < δ ∧ 0 < ε ∧
      ∀ x ∈ ball x₀ δ, ∀ v : ℂ, ‖v-deriv f x‖ ≤ ε → 0 < L v := by
  have hPos : ∃ L : ℂ →L[ℝ] ℝ, 0 < L (deriv f x₀) := by
    by_cases h : (deriv f x₀).re=0
    · have hn : (deriv f x₀).im≠0 := by
        intro h'
        exact hReg (Complex.ext (by simpa using h) (by simpa using h'))
      exact ⟨(deriv f x₀).im • Complex.imCLM,mul_self_pos.mpr hn⟩
    exact ⟨(deriv f x₀).re • Complex.reCLM,mul_self_pos.mpr h⟩
  obtain ⟨L,hL⟩ := hPos
  let c := L (deriv f x₀)/2
  have hc : 0 < c := half_pos hL
  have hC : Continuous (fun x => L (deriv f x)) :=
    L.continuous.comp ((hf.of_le (show (1 : ℕ∞ω) ≤ ∞ by simp)).continuous_deriv_one)
  have hOp : IsOpen {x : ℝ | c < L (deriv f x)} := isOpen_lt continuous_const hC
  have hM : x₀ ∈ {x : ℝ | c < L (deriv f x)} := half_lt_self hL
  obtain ⟨δ,hδ,hO⟩ := Metric.isOpen_iff.mp hOp x₀ hM
  let ε := c/(2*(‖L‖+1))
  have hε : 0 < ε := by dsimp [ε]; positivity
  refine ⟨L,δ,ε,hδ,hε,?_⟩
  intro x hx v hv
  have hC₀ : c < L (deriv f x) := hO hx
  have hD : ‖L (v-deriv f x)‖ ≤ ‖L‖*ε := L.le_opNorm_of_le hv
  have hSmall : ‖L‖*ε < c := by
    have hEq : ε*(‖L‖+1)=c/2 := by
      dsimp only [ε]
      have hne : ‖L‖+1 ≠ 0 := by positivity
      field_simp
    linarith
  have hVal : |L v-L (deriv f x)| < c := by
    rw [←map_sub,←Real.norm_eq_abs]
    exact hD.trans_lt hSmall
  linarith [(abs_lt.mp hVal).1]


end WP.Spectral.RelativeGeodesic

end

section

/-! Relative smooth gluing of the common stationary tails of a
rail-escape family to the literal original parameterized arc. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4200000

open Function Metric Set
open scoped ContDiff Topology

namespace WP.Spectral.RelativeGeodesic

private theorem rail_glue_deriv_eq
    {f g : ℝ → ℂ} {a b x : ℝ} (hab : a<b) (hx : x ∈ Icc a b)
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (he : EqOn f g (Icc a b)) :
    deriv f x=deriv g x :=
  UniqueDiffWithinAt.eq_deriv _ (uniqueDiffOn_Icc hab x hx)
    ((hf.differentiable (by simp) x).hasDerivAt.hasDerivWithinAt)
    (((hg.differentiable (by simp) x).hasDerivAt.hasDerivWithinAt).congr_of_mem he hx)

/-- Relative tail gluing keeps every slice embedded and regular,
retains strict final avoidance of the physical rail, and yields the
literal original curve outside the active compact time interval. The
initial C1 error can be prescribed before the smooth track is chosen. -/
theorem exists_relative_smooth_rail_gluing_preserving_convex_values
    (f : ℝ → ℂ) (hf : ContDiff ℝ ∞ f) {a b ζ : ℝ} (hab : a<b) (hζ : 0<ζ)
    (hRegA : deriv f a≠0) (hRegB : deriv f b≠0)
    (U : Set ℂ) (hU : IsOpen U)
    (L : ℂ →L[ℝ] ℝ) (Q : Set ℝ) (hQ : Convex ℝ Q)
    {c d : ℝ} (hac : a<c) (hdb : d<b)
    (hOuterA : ∀ x ∈ Icc a c, L (f x) ∈ Q)
    (hOuterB : ∀ x ∈ Icc d b, L (f x) ∈ Q) :
    let J := Icc a b
    ∃ η > (0 : ℝ), ∀ (l u : ℝ), a<l → u<b →
      ∀ F : ℝ×ℝ → ℂ, ContDiff ℝ ∞ F →
      F (0,a)=f a → F (0,b)=f b →
      (∀ x ∈ J, ‖F (0,x)-f x‖ ≤ η ∧ ‖deriv (fun y => F (0,y)) x-deriv f x‖ ≤ η) →
      (∀ s : unitInterval, InjOn (fun x => F (s.val,x)) J ∧
        MapsTo (fun x => F (s.val,x)) J U ∧ ∀ x ∈ J, deriv (fun y => F (s.val,y)) x ≠ 0) →
      (∀ x ∈ J, L (F (1,x)) ∈ Q) →
      (∀ s x, x ≤ l → F (s,x)=F (0,x)) →
      (∀ s x, u ≤ x → F (s,x)=F (0,x)) →
      ∃ G : ℝ×ℝ → ℂ, ContDiff ℝ ∞ G ∧
        (∀ s x, x ∉ Ioo a b → G (s,x)=f x) ∧
        (∀ x ∈ J, ‖G (0,x)-f x‖ ≤ ζ ∧ ‖deriv (fun y => G (0,y)) x-deriv f x‖ ≤ ζ) ∧
        (∀ s : unitInterval, InjOn (fun x => G (s.val,x)) J ∧
          MapsTo (fun x => G (s.val,x)) J U ∧ ∀ x ∈ J, deriv (fun y => G (s.val,y)) x ≠ 0) ∧
        ∀ x ∈ J, L (G (1,x)) ∈ Q := by
  let J := Icc a b
  obtain ⟨K,hK,hKbound⟩ := exists_uniform_smooth_transition_derivative_bound
  obtain ⟨LA,δA,εA,hδA,hεA,hLA⟩ := exists_robust_positive_original_endpoint_velocity f hf a hRegA
  obtain ⟨LB,δB,εB,hδB,hεB,hLB⟩ := exists_robust_positive_original_endpoint_velocity f hf b hRegB
  let tolerance := min ζ (min εA εB)
  let η := tolerance/(K+2)
  have hK₂ : 0<K+2 := by linarith
  have htolerance : 0<tolerance := lt_min hζ (lt_min hεA hεB)
  have hη : 0<η := div_pos htolerance hK₂
  have hηeq : (K+2)*η=tolerance := mul_div_cancel₀ _ hK₂.ne'
  have hηle : η≤(K+2)*η := by nlinarith
  have hηζ : (K+2)*η≤ζ := hηeq ▸ min_le_left _ _
  have hηA : (K+2)*η≤εA := hηeq ▸ (min_le_right _ _).trans (min_le_left _ _)
  have hηB : (K+2)*η≤εB := hηeq ▸ (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨η,hη,?_⟩
  intro l u hal hub F hF hFa hFb hNearF hSafe hFinal hTailL hTailR
  let f₀ (x : ℝ) := F (0,x)
  have hf₀ : ContDiff ℝ ∞ f₀ := hF.comp (contDiff_const.prodMk contDiff_id)
  let κ := min ((b-a)/4) (min ((l-a)/2) (min ((b-u)/2) (min ((c-a)/2) (min ((b-d)/2) (min (δA/2) (δB/2))))))
  have hκ : 0<κ := by
    apply lt_min (by linarith)
    exact lt_min (by linarith) (lt_min (by linarith)
      (lt_min (by linarith) (lt_min (by linarith) (lt_min (half_pos hδA) (half_pos hδB)))))
  have hκ₀ : κ ≤ (b-a)/4 := min_le_left _ _
  have hκ₁ : κ ≤ (l-a)/2 := (min_le_right _ _).trans (min_le_left _ _)
  have hκ₂ : κ ≤ (b-u)/2 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hκ₃ : κ ≤ (c-a)/2 := (min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_left _ _)))
  have hκ₄ : κ ≤ (b-d)/2 := (min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
  have hκA : κ ≤ δA/2 := (min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_left _ _)))))
  have hκB : κ ≤ δB/2 := (min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_right _ _)))))
  let P (z : unitInterval × J) := F (z.1.val,z.2.val)
  have hP : Continuous P := hF.continuous.comp
    ((continuous_subtype_val.comp continuous_fst).prodMk (continuous_subtype_val.comp continuous_snd))
  have hInjP (s : unitInterval) : Injective (fun x : J => P (s,x)) := by
    intro x y h
    exact Subtype.ext ((hSafe s).1 x.prop y.prop h)
  obtain ⟨δ,hδ,hFar⟩ := exists_uniform_far_injectivity_of_approximation P hP hInjP (half_pos hκ)
  have hImage : range P ⊆ U := by
    rintro _ ⟨⟨s,x⟩,rfl⟩
    exact (hSafe s).2.1 x.prop
  obtain ⟨ε,hε,hThick⟩ := (isCompact_range hP).exists_thickening_subset_open hU hImage
  let gap := min δ (ε/2)
  have hGap : 0<gap := lt_min hδ (half_pos hε)
  let w := min (κ/4) (gap/(2*(η+1)))
  have hw : 0<w := lt_min (by positivity) (by positivity)
  have hwκ : w≤κ/4 := min_le_left _ _
  have hwGap : w*η≤gap := by
    have hW := (le_div_iff₀ (by positivity : 0<2*(η+1))).mp
      (min_le_right (κ/4) (gap/(2*(η+1))))
    nlinarith
  let p (x : ℝ) := Real.smoothTransition ((x-a)/w)
  let q (x : ℝ) := Real.smoothTransition ((b-x)/w)
  let ψ (x : ℝ) := p x*q x
  let G (z : ℝ×ℝ) := f z.2+ψ z.2 • (F z-f z.2)
  let H (s x : ℝ) := G (s,x)
  have hp : ContDiff ℝ ∞ p :=
    Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)
  have hq : ContDiff ℝ ∞ q :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const _)
  have hG : ContDiff ℝ ∞ G := (hf.comp contDiff_snd).add
    (((hp.mul hq).comp contDiff_snd).smul (hF.sub (hf.comp contDiff_snd)))
  have hHs (s : ℝ) : ContDiff ℝ ∞ (H s) := hG.comp (contDiff_const.prodMk contDiff_id)
  have hFs (s : ℝ) : ContDiff ℝ ∞ (fun x => F (s,x)) := hF.comp (contDiff_const.prodMk contDiff_id)
  have hp₀ (x : ℝ) (hx : x≤a) : p x=0 :=
    Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx) hw.le)
  have hq₀ (x : ℝ) (hx : b≤x) : q x=0 :=
    Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx) hw.le)
  have hp₁ (x : ℝ) (hx : a+w≤x) : p x=1 :=
    Real.smoothTransition.one_of_one_le ((le_div_iff₀ hw).mpr (by linarith))
  have hq₁ (x : ℝ) (hx : x≤b-w) : q x=1 :=
    Real.smoothTransition.one_of_one_le ((le_div_iff₀ hw).mpr (by linarith))
  have hMid (s : ℝ) : EqOn (H s) (fun x => F (s,x)) (Icc (a+w) (b-w)) := by
    intro x hx
    change f x+(p x*q x) • (F (s,x)-f x)=F (s,x)
    rw [hp₁ x hx.1,hq₁ x hx.2,one_mul,one_smul,add_comm,sub_add_cancel]
  let QL (x : ℝ) := f x+p x • (f₀ x-f x)
  let QR (x : ℝ) := f x+q x • (f₀ x-f x)
  obtain ⟨hQL,_,_,hErrL⟩ := norm_deriv_left_tail_blend_sub_le K hK hKbound f f₀ hf hf₀ hw hη.le hFa.symm
    (fun x hx => by
      rw [norm_sub_rev]
      exact (hNearF x ⟨hx.1,by linarith [hx.2]⟩).2)
  obtain ⟨hQR,_,_,hErrR⟩ := norm_deriv_right_tail_blend_sub_le K hK hKbound f f₀ hf hf₀ hw hη.le hFb.symm
    (fun x hx => by
      rw [norm_sub_rev]
      exact (hNearF x ⟨by linarith [hx.1],hx.2⟩).2)
  have hLeft (s : ℝ) : EqOn (H s) QL (Icc a (a+w)) := by
    intro x hx
    change f x+(p x*q x) • (F (s,x)-f x)=f x+p x • (f₀ x-f x)
    rw [hTailL s x (by linarith [hx.2]),hq₁ x (by linarith [hx.2]),mul_one]
  have hRight (s : ℝ) : EqOn (H s) QR (Icc (b-w) b) := by
    intro x hx
    change f x+(p x*q x) • (F (s,x)-f x)=f x+q x • (f₀ x-f x)
    rw [hTailR s x (by linarith [hx.1]),hp₁ x (by linarith [hx.1]),one_mul]
  have hDLeft (s x : ℝ) (hx : x∈Icc a (a+w)) : deriv (H s) x=deriv QL x :=
    rail_glue_deriv_eq (by linarith) hx (hHs s) hQL (hLeft s)
  have hDRight (s x : ℝ) (hx : x∈Icc (b-w) b) : deriv (H s) x=deriv QR x :=
    rail_glue_deriv_eq (by linarith) hx (hHs s) hQR (hRight s)
  have hDMid (s x : ℝ) (hx : x∈Icc (a+w) (b-w)) :
      deriv (H s) x=deriv (fun y => F (s,y)) x :=
    rail_glue_deriv_eq (by linarith) hx (hHs s) (hFs s) (hMid s)
  have hDNearL (s x : ℝ) (hx : x∈Icc a (a+w)) : ‖deriv (H s) x-deriv f x‖ ≤ (K+2)*η := by
    have hJ : x∈J := ⟨hx.1,by linarith [hx.2]⟩
    have h := (hErrL x hx).2
    change ‖deriv QL x-deriv f₀ x‖ ≤ (K+1)*η at h
    rw [hDLeft s x hx]
    calc
      _ ≤ ‖deriv QL x-deriv f₀ x‖ + ‖deriv f₀ x-deriv f x‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ (K+2)*η := by linarith [h,(hNearF x hJ).2]
  have hDNearR (s x : ℝ) (hx : x∈Icc (b-w) b) : ‖deriv (H s) x-deriv f x‖ ≤ (K+2)*η := by
    have hJ : x∈J := ⟨by linarith [hx.1],hx.2⟩
    have h := (hErrR x hx).2
    change ‖deriv QR x-deriv f₀ x‖ ≤ (K+1)*η at h
    rw [hDRight s x hx]
    calc
      _ ≤ ‖deriv QR x-deriv f₀ x‖ + ‖deriv f₀ x-deriv f x‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ (K+2)*η := by linarith [h,(hNearF x hJ).2]
  have hPositiveL (s x : ℝ) (hx : x∈Icc a (a+κ)) : 0 < LA (deriv (H s) x) := by
    have hJ : x∈J := ⟨hx.1,by linarith [hx.2]⟩
    apply hLA x (by
      rw [mem_ball,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hx.1)]
      linarith [hx.2])
    by_cases h : x≤a+w
    · exact (hDNearL s x ⟨hx.1,h⟩).trans hηA
    rw [hDMid s x ⟨le_of_not_ge h,by linarith [hx.2]⟩]
    have hD := rail_glue_deriv_eq hal ⟨hx.1,by linarith [hx.2]⟩
      (hFs s) hf₀ (fun z hz => hTailL s z hz.2)
    rw [hD]
    exact ((hNearF x hJ).2.trans hηle).trans hηA
  have hPositiveR (s x : ℝ) (hx : x∈Icc (b-κ) b) : 0 < LB (deriv (H s) x) := by
    have hJ : x∈J := ⟨by linarith [hx.1],hx.2⟩
    apply hLB x (by
      rw [mem_ball,Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr hx.2)]
      linarith [hx.1])
    by_cases h : b-w≤x
    · exact (hDNearR s x ⟨h,hx.2⟩).trans hηB
    rw [hDMid s x ⟨by linarith [hx.1],le_of_not_ge h⟩]
    have hD := rail_glue_deriv_eq hub ⟨by linarith [hx.1],hx.2⟩
      (hFs s) hf₀ (fun z hz => hTailR s z hz.1)
    rw [hD]
    exact ((hNearF x hJ).2.trans hηle).trans hηB
  have hError (s x : ℝ) (hx : x∈J) : ‖H s x-F (s,x)‖≤gap := by
    by_cases h : x≤a+w
    · have hE : ‖QL x-f₀ x‖≤w*η := (hErrL x ⟨hx.1,h⟩).1
      rw [hLeft s ⟨hx.1,h⟩,hTailL s x (by linarith)]
      exact hE.trans hwGap
    by_cases h' : b-w≤x
    · have hE : ‖QR x-f₀ x‖≤w*η := (hErrR x ⟨h',hx.2⟩).1
      rw [hRight s ⟨h',hx.2⟩,hTailR s x (by linarith)]
      exact hE.trans hwGap
    rw [hMid s ⟨le_of_not_ge h,le_of_not_ge h'⟩,sub_self,norm_zero]
    exact hGap.le
  have hJoined (s : unitInterval) : InjOn (H s.val) J := by
    have hOrdered (x y : ℝ) (hx : x∈J) (hy : y∈J) (hxy : x<y) : H s.val x≠H s.val y := by
      by_cases h : κ/2≤y-x
      · let xx : J := ⟨x,hx⟩
        let yy : J := ⟨y,hy⟩
        have hD : κ/2≤dist xx yy := by
          change κ/2≤dist x y
          rwa [dist_comm x y,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hxy.le)]
        apply hFar (fun p : unitInterval×J => H p.1.val p.2.val) _ s xx yy hD
        intro p
        change dist (H p.1.val p.2.val) (F (p.1.val,p.2.val)) ≤ δ
        rw [dist_eq_norm]
        exact (hError _ _ p.2.prop).trans (min_le_left _ _)
      have hNe (L' : ℂ →L[ℝ] ℝ) (hL' : ∀ z∈Icc x y, 0<L' (deriv (H s.val) z)) : H s.val x≠H s.val y := by
        have HM : StrictMonoOn (L' ∘ H s.val) (Icc x y) := by
          apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
            (L'.continuous.comp (hHs s.val).continuous).continuousOn
          intro z hz
          have hE := (L'.hasFDerivAt.comp_hasDerivAt z
            ((hHs s.val).differentiable (by simp) z).hasDerivAt).deriv
          rw [hE]
          exact hL' z (interior_subset hz)
        intro hEq
        exact (HM ⟨le_rfl,hxy.le⟩ ⟨hxy.le,le_rfl⟩ hxy).ne (congrArg L' hEq)
      by_cases hL : x≤a+w
      · apply hNe LA
        intro z hz
        exact hPositiveL _ _ ⟨hx.1.trans hz.1,by linarith [hz.2,lt_of_not_ge h]⟩
      by_cases hR : b-w≤y
      · apply hNe LB
        intro z hz
        exact hPositiveR _ _ ⟨by linarith [hz.1,lt_of_not_ge h],hz.2.trans hy.2⟩
      rw [hMid _ ⟨le_of_not_ge hL,by linarith [lt_of_not_ge hR,hxy]⟩,
        hMid _ ⟨by linarith [lt_of_not_ge hL,hxy],le_of_not_ge hR⟩]
      exact fun he => hxy.ne ((hSafe s).1 hx hy he)
    intro x hx y hy he
    rcases lt_trichotomy x y with h | h | h
    · exact (hOrdered x y hx hy h he).elim
    · exact h
    · exact (hOrdered y x hy hx h he.symm).elim
  refine ⟨G,hG,?_,?_,?_,?_⟩
  · intro s x hx
    change f x+(p x*q x) • (F (s,x)-f x)=f x
    rcases not_and_or.mp (show ¬ (a<x ∧ x<b) from hx) with h | h
    · simp [hp₀ x (le_of_not_gt h)]
    · simp [hq₀ x (le_of_not_gt h)]
  · intro x hx
    have hψ₀ : 0≤ψ x := mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)
    have hψ₁ : ψ x≤1 :=
      (mul_le_of_le_one_left (Real.smoothTransition.nonneg _) (Real.smoothTransition.le_one _)).trans
        (Real.smoothTransition.le_one _)
    have hInitPos : ‖G (0,x)-f x‖ ≤ ζ := by
      change ‖f x+ψ x • (f₀ x-f x)-f x‖≤ζ
      rw [show f x+ψ x • (f₀ x-f x)-f x=ψ x • (f₀ x-f x) by abel,norm_smul,
        Real.norm_eq_abs,abs_of_nonneg hψ₀]
      exact (mul_le_of_le_one_left (norm_nonneg _) hψ₁).trans (((hNearF x hx).1.trans hηle).trans hηζ)
    refine ⟨hInitPos,?_⟩
    by_cases h : x≤a+w
    · exact (hDNearL 0 x ⟨hx.1,h⟩).trans hηζ
    by_cases h' : b-w≤x
    · exact (hDNearR 0 x ⟨h',hx.2⟩).trans hηζ
    change ‖deriv (H 0) x-deriv f x‖ ≤ ζ
    rw [hDMid 0 x ⟨le_of_not_ge h,le_of_not_ge h'⟩]
    exact ((hNearF x hx).2.trans hηle).trans hηζ
  · intro s
    refine ⟨hJoined s,?_,?_⟩
    · intro x hx
      have hTrack : F (s.val,x) ∈ range P := ⟨(s,⟨x,hx⟩),rfl⟩
      apply hThick (ball_subset_thickening hTrack ε ?_)
      rw [mem_ball,dist_eq_norm]
      exact (hError s.val x hx).trans_lt ((min_le_right _ _).trans_lt (half_lt_self hε))
    · intro x hx
      change deriv (H s.val) x≠0
      by_cases h : x≤a+w
      · intro he
        have hh := hPositiveL s.val x ⟨hx.1,by linarith⟩
        rw [he,map_zero] at hh
        exact (lt_irrefl _ hh).elim
      by_cases h' : b-w≤x
      · intro he
        have hh := hPositiveR s.val x ⟨by linarith,hx.2⟩
        rw [he,map_zero] at hh
        exact (lt_irrefl _ hh).elim
      rw [hDMid s.val x ⟨le_of_not_ge h,le_of_not_ge h'⟩]
      exact (hSafe s).2.2 x hx
  · intro x hx
    by_cases h : x≤a+w
    · have hf' := hOuterA x ⟨hx.1,by linarith⟩
      have hF' := hFinal x hx
      change L (H 1 x) ∈ Q
      rw [hLeft 1 ⟨hx.1,h⟩]
      have he : QL x=(1-p x) • f x+p x • f₀ x := by unfold QL; module
      rw [he,map_add,map_smul,map_smul]
      have hTail := hTailL 1 x (by linarith)
      change F (1,x)=f₀ x at hTail
      rw [←hTail]
      exact hQ hf' hF' (sub_nonneg.mpr (Real.smoothTransition.le_one _))
        (Real.smoothTransition.nonneg _) (sub_add_cancel _ _)
    by_cases h' : b-w≤x
    · have hf' := hOuterB x ⟨by linarith,hx.2⟩
      have hF' := hFinal x hx
      change L (H 1 x) ∈ Q
      rw [hRight 1 ⟨h',hx.2⟩]
      have he : QR x=(1-q x) • f x+q x • f₀ x := by unfold QR; module
      rw [he,map_add,map_smul,map_smul]
      have hTail := hTailR 1 x (by linarith)
      change F (1,x)=f₀ x at hTail
      rw [←hTail]
      exact hQ hf' hF' (sub_nonneg.mpr (Real.smoothTransition.le_one _))
        (Real.smoothTransition.nonneg _) (sub_add_cancel _ _)
    change L (H 1 x) ∈ Q
    rw [hMid 1 ⟨le_of_not_ge h,le_of_not_ge h'⟩]
    exact hFinal x hx

/-- Restore the literal original endpoint germs while retaining strict terminal avoidance. -/
theorem exists_relative_smooth_rail_escape_gluing
    (f : ℝ → ℂ) (hf : ContDiff ℝ ∞ f) {a b ζ : ℝ} (hab : a<b) (hζ : 0<ζ)
    (hRegA : deriv f a≠0) (hRegB : deriv f b≠0)
    (U : Set ℂ) (hU : IsOpen U)
    (L : ℂ →L[ℝ] ℝ) (r : ℝ)
    {c d : ℝ} (hac : a<c) (hdb : d<b)
    (hOuterA : ∀ x ∈ Icc a c, L (f x)<r)
    (hOuterB : ∀ x ∈ Icc d b, L (f x)<r) :
    let J := Icc a b
    ∃ η > (0 : ℝ), ∀ (l u : ℝ), a<l → u<b →
      ∀ F : ℝ×ℝ → ℂ, ContDiff ℝ ∞ F →
      F (0,a)=f a → F (0,b)=f b →
      (∀ x ∈ J, ‖F (0,x)-f x‖ ≤ η ∧ ‖deriv (fun y => F (0,y)) x-deriv f x‖ ≤ η) →
      (∀ s : unitInterval, InjOn (fun x => F (s.val,x)) J ∧
        MapsTo (fun x => F (s.val,x)) J U ∧ ∀ x ∈ J, deriv (fun y => F (s.val,y)) x ≠ 0) →
      (∀ x ∈ J, L (F (1,x)) < r) →
      (∀ s x, x ≤ l → F (s,x)=F (0,x)) →
      (∀ s x, u ≤ x → F (s,x)=F (0,x)) →
      ∃ G : ℝ×ℝ → ℂ, ContDiff ℝ ∞ G ∧
        (∀ s x, x ∉ Ioo a b → G (s,x)=f x) ∧
        (∀ x ∈ J, ‖G (0,x)-f x‖ ≤ ζ ∧ ‖deriv (fun y => G (0,y)) x-deriv f x‖ ≤ ζ) ∧
        (∀ s : unitInterval, InjOn (fun x => G (s.val,x)) J ∧
          MapsTo (fun x => G (s.val,x)) J U ∧ ∀ x ∈ J, deriv (fun y => G (s.val,y)) x ≠ 0) ∧
        ∀ x ∈ J, L (G (1,x)) < r :=
  exists_relative_smooth_rail_gluing_preserving_convex_values f hf hab hζ hRegA hRegB U hU L (Iio r) (convex_Iio r) hac hdb hOuterA hOuterB


end WP.Spectral.RelativeGeodesic

end
