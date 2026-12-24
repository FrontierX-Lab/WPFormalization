import Math.Analysis.PolygonEarMotion
import Math.Analysis.RoundedSecantArc
import Math.Analysis.SmoothPolygonArcFamily
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Topology.UniformSpace.HeineCantor

/-! Stable affine vertex changes of original timed polygon arcs, with fixed tail vertices. -/

section

/-! A fine secant approximation differs from a smooth arc by an
arbitrarily small Lipschitz error, with the original time parameter. -/

noncomputable section
set_option autoImplicit false

open Set

namespace WP.Spectral.RelativeGeodesic

/-- The error bounds on successive affine chords glue with no loss of
the Lipschitz constant on the full original interval. -/
theorem glue_lipschitz_errors_over_ordered_partition
    {E : Type*} [NormedAddCommGroup E] (d : ℝ → E)
    (t : ℕ → ℝ) (ht : Monotone t) (L : ℝ) (n : ℕ)
    (hLocal : ∀ i < n, ∀ x ∈ Icc (t i) (t (i + 1)), ∀ y ∈ Icc (t i) (t (i + 1)),
      ‖d y - d x‖ ≤ L * |y - x|) :
    ∀ x ∈ Icc (t 0) (t n), ∀ y ∈ Icc (t 0) (t n), ‖d y - d x‖ ≤ L * |y - x| := by
  have go (x : ℝ) (hx : x ∈ Icc (t 0) (t n)) (y : ℝ) (hy : y ∈ Icc (t 0) (t n))
      (hxy : x ≤ y) : ‖d y - d x‖ ≤ L * (y - x) := by
    induction n generalizing x y with
    | zero =>
      have hx' := le_antisymm hx.2 hx.1
      have hy' := le_antisymm hy.2 hy.1
      simp only [hx', hy', sub_self, norm_zero, mul_zero, le_refl]
    | succ n ih =>
      have hOld := fun (i : ℕ) (hi : i < n) => hLocal i (hi.trans (Nat.lt_succ_self _))
      by_cases hy₀ : y ≤ t n
      · exact ih hOld x ⟨hx.1, hxy.trans hy₀⟩ y ⟨hy.1, hy₀⟩ hxy
      by_cases hx₀ : t n ≤ x
      · simpa only [abs_of_nonneg (sub_nonneg.mpr hxy)] using
          hLocal n (Nat.lt_succ_self _) x ⟨hx₀, hx.2⟩ y ⟨hx₀.trans hxy, hy.2⟩
      have hp := ht (Nat.zero_le n)
      have hL := ih hOld x ⟨hx.1, le_of_not_ge hx₀⟩ (t n) ⟨hp, le_rfl⟩ (le_of_not_ge hx₀)
      have hR := hLocal n (Nat.lt_succ_self _) (t n) ⟨le_rfl, ht (Nat.le_succ _)⟩
        y ⟨le_of_not_ge hy₀, hy.2⟩
      rw [abs_of_nonneg (sub_nonneg.mpr (le_of_not_ge hy₀))] at hR
      calc
        ‖d y - d x‖ = ‖(d y - d (t n)) + (d (t n) - d x)‖ := by rw [sub_add_sub_cancel]
        _ ≤ ‖d y - d (t n)‖ + ‖d (t n) - d x‖ := norm_add_le _ _
        _ ≤ L * (y - x) := by linarith
  intro x hx y hy
  rcases le_total x y with hxy | hyx
  · simpa only [abs_of_nonneg (sub_nonneg.mpr hxy)] using go x hx y hy hxy
  · rw [abs_of_nonpos (sub_nonpos.mpr hyx), neg_sub, norm_sub_rev]
    exact go y hy x hx hyx


end WP.Spectral.RelativeGeodesic

end

section

/-! Small Lipschitz perturbations preserve the original compact arc.
This formulation also covers the piecewise affine secant approximation. -/

noncomputable section
set_option autoImplicit false

open Set

namespace WP.Spectral.RelativeGeodesic

/-- A perturbation whose error has smaller Lipschitz constant than the
old arc's inverse bound gives an injective linear interpolation in the
original parameter, even before smoothing its finitely many corners. -/
theorem injOn_arc_interpolation_of_small_lipschitz_error
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (q d : ℝ → E) (J : Set ℝ) {c L τ : ℝ} (hL : L < c)
    (hτ : τ ∈ Icc (0 : ℝ) 1)
    (hLower : ∀ s ∈ J, ∀ t ∈ J, c * |t - s| ≤ ‖q t - q s‖)
    (hPert : ∀ s ∈ J, ∀ t ∈ J, ‖d t - d s‖ ≤ L * |t - s|) :
    InjOn (fun s => q s + τ • d s) J := by
  intro s hs t ht he
  by_contra hne
  have hEq : q t - q s = -(τ • (d t - d s)) := by
    have hZero : (q t + τ • d t) - (q s + τ • d s) = 0 := sub_eq_zero.mpr he.symm
    rw [smul_sub]
    calc
      q t - q s = ((q t + τ • d t) - (q s + τ • d s)) - (τ • d t - τ • d s) := by abel
      _ = _ := by rw [hZero, zero_sub]
  have hNZ : 0 < |t - s| := abs_pos.mpr (sub_ne_zero.mpr (fun he => hne he.symm))
  have hAbs : |τ| ≤ 1 := by simpa only [abs_of_nonneg hτ.1] using hτ.2
  have hNorm : ‖q t - q s‖ ≤ ‖d t - d s‖ := by
    rw [hEq, norm_neg, norm_smul, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) hAbs
  exact (mul_lt_mul_of_pos_right hL hNZ).not_ge
    ((hLower s hs t ht).trans (hNorm.trans (hPert s hs t ht)))


end WP.Spectral.RelativeGeodesic

end

section

/-! A compact simple polygonal arc has a positive inverse Lipschitz
bound in its exact affine time parameter, including at the corners. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000

open Metric Set

namespace WP.Spectral.RelativeGeodesic

/-- Nearby arc parameters lie on at most two adjacent cells, where a
shared positive projection controls distances. Compactness supplies the
remaining distances. -/
theorem exists_inverse_lipschitz_bound_of_embedded_polyline
    (t : ℕ → ℝ) (ht : StrictMono t) (n : ℕ) (hn : 0 < n)
    (w : ℕ → ℂ) (p : ℝ → ℂ) (hp : Continuous p)
    (hInj : InjOn p (Icc (t 0) (t (n+1))))
    {d : ℝ} (hd : 0 < d) (hGap : ∀ i ≤ n, d ≤ t (i+1)-t i) :
    let v (i : ℕ) := (t (i+1)-t i)⁻¹ • (w (i+1)-w i)
    let A (i : ℕ) (x : ℝ) := w i + (x-t i) • v i
    (∀ i ≤ n, EqOn p (A i) (Icc (t i) (t (i+1)))) →
    ∃ c > (0 : ℝ), ∀ x ∈ Icc (t 0) (t (n+1)), ∀ y ∈ Icc (t 0) (t (n+1)),
      c * |y-x| ≤ ‖p y-p x‖ := by
  let v (i : ℕ) := (t (i+1)-t i)⁻¹ • (w (i+1)-w i)
  let A (i : ℕ) (x : ℝ) := w i + (x-t i) • v i
  let J := Icc (t 0) (t (n+1))
  dsimp only
  intro hA
  have hVertex (i : ℕ) : A i (t (i+1)) = w (i+1) := by
    have hN := sub_ne_zero.mpr (ht (Nat.lt_succ_self i)).ne'
    dsimp only [A,v]
    rw [smul_smul,mul_inv_cancel₀ hN,one_smul,add_comm,sub_add_cancel]
  have hRecenter (i : ℕ) (x : ℝ) : A i x = w (i+1) + (x-t (i+1)) • v i := by
    rw [← hVertex]
    dsimp only [A]
    rw [add_assoc,←add_smul]
    congr 2
    ring
  have hProjectionDiff (L : ℂ →L[ℝ] ℝ) (i : ℕ) (hi : i ≤ n)
      (x y : ℝ) (hx : x ∈ Icc (t i) (t (i+1))) (hy : y ∈ Icc (t i) (t (i+1))) :
      L (p y-p x) = (y-x)*L (v i) := by
    rw [hA i hi hx,hA i hi hy]
    change L ((w i + (y-t i) • v i) - (w i + (x-t i) • v i)) = (y-x)*L (v i)
    simp only [map_sub,map_add,map_smul,smul_eq_mul]
    ring
  have hLocal (i : ℕ) (hi : i < n) :
      ∃ c > (0 : ℝ), ∀ x y : ℝ, x ∈ Icc (t i) (t (i+2)) → y ∈ Icc (t i) (t (i+2)) →
        x ≤ y → c * (y-x) ≤ ‖p y-p x‖ := by
    have hSub : Icc (t i) (t (i+2)) ⊆ J :=
      Icc_subset_Icc (ht.monotone (Nat.zero_le _)) (ht.monotone (by omega))
    obtain ⟨L,hL₀,hL₁⟩ := exists_positive_projection_of_embedded_two_affine_edges p
      (ht (Nat.lt_succ_self i)) (ht (Nat.lt_succ_self (i+1))) (hInj.mono hSub)
      (w (i+1)) (v i) (v (i+1)) (fun x hx => (hA i hi.le hx).trans (hRecenter i x))
      (hA (i+1) (by omega))
    let s := min (L (v i)) (L (v (i+1)))
    let D := ‖L‖ + 1
    have hD : 0 < D := by positivity
    refine ⟨s/D,div_pos (lt_min hL₀ hL₁) hD,fun x y hx hy hxy => ?_⟩
    have hSlope₀ : s ≤ L (v i) := min_le_left _ _
    have hSlope₁ : s ≤ L (v (i+1)) := min_le_right _ _
    have hProj : s*(y-x) ≤ L (p y-p x) := by
      by_cases hBefore : y ≤ t (i+1)
      · rw [hProjectionDiff L i hi.le x y ⟨hx.1,hxy.trans hBefore⟩ ⟨hy.1,hBefore⟩,mul_comm (y-x)]
        exact mul_le_mul_of_nonneg_right hSlope₀ (sub_nonneg.mpr hxy)
      by_cases hAfter : t (i+1) ≤ x
      · rw [hProjectionDiff L (i+1) (by omega) x y ⟨hAfter,hx.2⟩ ⟨hAfter.trans hxy,hy.2⟩,mul_comm (y-x)]
        exact mul_le_mul_of_nonneg_right hSlope₁ (sub_nonneg.mpr hxy)
      let z := t (i+1)
      have hz0 : z ∈ Icc (t i) (t (i+1)) := ⟨(ht (Nat.lt_succ_self _)).le,le_rfl⟩
      have hz1 : z ∈ Icc (t (i+1)) (t (i+2)) := ⟨le_rfl,(ht (Nat.lt_succ_self _)).le⟩
      have hxz := le_of_not_ge hAfter
      have hzy := le_of_not_ge hBefore
      have h₀ := hProjectionDiff L i hi.le x z ⟨hx.1,hxz⟩ hz0
      have h₁ := hProjectionDiff L (i+1) (by omega) z y hz1 ⟨hzy,hy.2⟩
      rw [←sub_add_sub_cancel (p y) (p z) (p x),map_add,h₁,h₀]
      nlinarith [mul_le_mul_of_nonneg_left hSlope₀ (sub_nonneg.mpr hxz),
        mul_le_mul_of_nonneg_left hSlope₁ (sub_nonneg.mpr hzy)]
    have hProjBound : L (p y-p x) ≤ D * ‖p y-p x‖ := by
      calc
        _ ≤ ‖L (p y-p x)‖ := by rw [Real.norm_eq_abs]; exact le_abs_self _
        _ ≤ ‖L‖ * ‖p y-p x‖ := L.le_opNorm _
        _ ≤ _ := mul_le_mul_of_nonneg_right (by dsimp [D]; linarith) (norm_nonneg _)
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ hD).mpr
    rw [mul_comm ‖p y-p x‖ D]
    exact hProj.trans hProjBound
  choose C hC hLocal' using hLocal
  have hUniform (k : ℕ) (hk : k ≤ n) : ∃ c > (0 : ℝ), ∀ i (hi : i < k),
      c ≤ C i (hi.trans_le hk) := by
    induction k with
    | zero => exact ⟨1,zero_lt_one,fun _ hi => (Nat.not_lt_zero _ hi).elim⟩
    | succ k ih =>
      obtain ⟨c,hc,hOld⟩ := ih (Nat.le_of_succ_le hk)
      refine ⟨min c (C k hk),lt_min hc (hC k hk),fun i hi => ?_⟩
      by_cases h : i = k
      · subst i
        exact min_le_right _ _
      · exact (min_le_left _ _).trans (hOld i (by omega))
  obtain ⟨c,hc,hCL⟩ := hUniform n le_rfl
  let Q (z : Unit × J) := p z.2
  have hQ : Continuous Q := hp.comp (continuous_subtype_val.comp continuous_snd)
  have hQInj (s : Unit) : Function.Injective (fun u : J => Q (s,u)) := by
    intro x y he
    exact Subtype.ext (hInj x.prop y.prop he)
  obtain ⟨ε,hε,hFar⟩ := exists_uniform_separation_of_compact_arc_family Q hQ hQInj hd
  let width := t (n+1)-t 0
  have hwidth : 0 < width := sub_pos.mpr (ht (by omega))
  let δ := min c (ε/width)
  have hδ : 0 < δ := lt_min hc (div_pos hε hwidth)
  have hOrd (x y : ℝ) (hx : x ∈ J) (hy : y ∈ J) (hxy : x ≤ y) :
      δ*(y-x) ≤ ‖p y-p x‖ := by
    by_cases hF : d ≤ y-x
    · have hDist : d ≤ dist (⟨y,hy⟩ : J) ⟨x,hx⟩ := by
        change d ≤ dist y x
        rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hxy)]
        exact hF
      have hB : ε ≤ ‖p y-p x‖ := by
        simpa only [Q,dist_eq_norm] using hFar () _ _ hDist
      have hWidth : y-x ≤ width := by dsimp only [width]; linarith [hx.1,hy.2]
      calc
        _ ≤ (ε/width)*(y-x) := mul_le_mul_of_nonneg_right (min_le_right _ _) (sub_nonneg.mpr hxy)
        _ ≤ (ε/width)*width := mul_le_mul_of_nonneg_left hWidth (div_pos hε hwidth).le
        _ = ε := div_mul_cancel₀ _ hwidth.ne'
        _ ≤ _ := hB
    obtain ⟨i,hi,hCell⟩ := exists_cell_of_finite_parameter_partition t (n+1) (by omega) x hx
    have hDouble : ∃ k<n, x ∈ Icc (t k) (t (k+2)) ∧ y ∈ Icc (t k) (t (k+2)) := by
      by_cases h : i < n
      · have hy' : y ≤ t (i+2) := by linarith [hCell.2,hGap (i+1) h]
        exact ⟨i,h,⟨hCell.1,hxy.trans hy'⟩,⟨hCell.1.trans hxy,hy'⟩⟩
      have he : i = n := by omega
      subst i
      obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
      have hx' : t k ≤ x := (ht (Nat.lt_succ_self _)).le.trans hCell.1
      exact ⟨k,by omega,⟨hx',hxy.trans hy.2⟩,⟨hx'.trans hxy,hy.2⟩⟩
    obtain ⟨k,hk,hx',hy'⟩ := hDouble
    exact (mul_le_mul_of_nonneg_right ((min_le_left _ _).trans (hCL k hk)) (sub_nonneg.mpr hxy)).trans
      (hLocal' k hk x y hx' hy' hxy)
  refine ⟨δ,hδ,?_⟩
  intro x hx y hy
  rcases le_total x y with hxy | hyx
  · simpa only [abs_of_nonneg (sub_nonneg.mpr hxy)] using hOrd x y hx hy hxy
  · rw [abs_of_nonpos (sub_nonpos.mpr hyx),neg_sub,norm_sub_rev]
    exact hOrd y x hy hx hyx


end WP.Spectral.RelativeGeodesic

end

section

/-! Sufficiently small independent vertex moves keep the exact original
polygonal parameter embedded through linear interpolation. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000

open Set

namespace WP.Spectral.RelativeGeodesic

/-- A compact embedded polygonal arc admits small independent changes of
its vertices, with uniform position control and injectivity throughout
the literal vertex interpolation. -/
theorem exists_stable_vertex_perturbation_of_embedded_polyline
    (t : ℕ → ℝ) (ht : StrictMono t) (n : ℕ) (hn : 0 < n)
    (w : ℕ → ℂ) (p : ℝ → ℂ) (hp : Continuous p)
    (hInj : InjOn p (Icc (t 0) (t (n+1))))
    {d η : ℝ} (hd : 0 < d) (hη : 0 < η) (hGap : ∀ i ≤ n, d ≤ t (i+1)-t i)
    (hP : ∀ i ≤ n, ∀ x ∈ Icc (t i) (t (i+1)),
      p x = w i + (x-t i) • ((t (i+1)-t i)⁻¹ • (w (i+1)-w i))) :
    ∃ ε > (0 : ℝ), ∀ z : ℕ → ℂ, (∀ i ≤ n+1, ‖z i-w i‖ ≤ ε) →
      ∃ q : ℝ → ℂ, Continuous q ∧
        (∀ i ≤ n, ∀ x ∈ Icc (t i) (t (i+1)),
          q x = z i + (x-t i) • ((t (i+1)-t i)⁻¹ • (z (i+1)-z i))) ∧
        (∀ x ∈ Icc (t 0) (t (n+1)), ‖q x-p x‖ ≤ η) ∧
        ∀ s ∈ Icc (0 : ℝ) 1, InjOn (fun x => p x+s • (q x-p x)) (Icc (t 0) (t (n+1))) := by
  obtain ⟨c,hc,hLower⟩ := exists_inverse_lipschitz_bound_of_embedded_polyline
    t ht n hn w p hp hInj hd hGap hP
  let ε := min η (c*d/4)
  have hε : 0 < ε := lt_min hη (by positivity)
  refine ⟨ε,hε,fun z hNear => ?_⟩
  obtain ⟨Q,hC,_,_,hQ⟩ := exists_continuous_parametric_polyline t ht
    (fun i _ => z i) (fun _ => continuous_const) n
  let q (x : ℝ) := Q (0,x)
  have hq : Continuous q := hC.comp (continuous_const.prodMk continuous_id)
  let e (x : ℝ) := q x-p x
  let u (i : ℕ) := z i-w i
  have hAffine (i : ℕ) (hi : i ≤ n) (x : ℝ) (hx : x ∈ Icc (t i) (t (i+1))) :
      e x = u i + (x-t i) • ((t (i+1)-t i)⁻¹ • (u (i+1)-u i)) := by
    change Q (0,x)-p x = _
    rw [hQ i hi 0 x hx,hP i hi x hx]
    dsimp only [u]
    module
  have hSlope (i : ℕ) (hi : i ≤ n) :
      ‖(t (i+1)-t i)⁻¹ • (u (i+1)-u i)‖ ≤ c/2 := by
    let h := t (i+1)-t i
    have hh : 0 < h := hd.trans_le (hGap i hi)
    have hB : ‖u (i+1)-u i‖ ≤ 2*ε := by
      calc
        _ ≤ ‖u (i+1)‖ + ‖u i‖ := norm_sub_le _ _
        _ ≤ 2*ε := by linarith [hNear i (by omega),hNear (i+1) (by omega)]
    change ‖h⁻¹ • (u (i+1)-u i)‖ ≤ c/2
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hh)]
    have hE : ε ≤ c*d/4 := min_le_right _ _
    have hD : d/h ≤ 1 := (div_le_one hh).mpr (hGap i hi)
    calc
      _ ≤ h⁻¹*(2*ε) := mul_le_mul_of_nonneg_left hB (inv_nonneg.mpr hh.le)
      _ ≤ h⁻¹ * (2 * (c*d/4)) :=
        mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr hh.le)
      _ = (c/2)*(d/h) := by ring
      _ ≤ c/2 := mul_le_of_le_one_right (half_pos hc).le hD
  have hErr (i : ℕ) (hi : i < n+1) (x : ℝ) (hx : x ∈ Icc (t i) (t (i+1)))
      (y : ℝ) (hy : y ∈ Icc (t i) (t (i+1))) : ‖e y-e x‖ ≤ (c/2)*|y-x| := by
    have he : e y-e x = (y-x) • ((t (i+1)-t i)⁻¹ • (u (i+1)-u i)) := by
      rw [hAffine i (by omega) y hy,hAffine i (by omega) x hx]
      module
    rw [he,norm_smul,Real.norm_eq_abs,mul_comm |y-x|]
    exact mul_le_mul_of_nonneg_right (hSlope i (by omega)) (abs_nonneg _)
  have hNorm (x : ℝ) (hx : x ∈ Icc (t 0) (t (n+1))) : ‖q x-p x‖ ≤ η := by
    obtain ⟨i,hi,hx'⟩ := exists_cell_of_finite_parameter_partition t (n+1) (by omega) x hx
    let r := (x-t i)/(t (i+1)-t i)
    have hh : 0 < t (i+1)-t i := sub_pos.mpr (ht (Nat.lt_succ_self _))
    have hr : r ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg (sub_nonneg.mpr hx'.1) hh.le,
      (div_le_one hh).mpr (sub_le_sub_right hx'.2 _)⟩
    have he : e x = (1-r) • u i + r • u (i+1) := by
      rw [hAffine i (by omega) x hx']
      dsimp only [r]
      module
    change ‖e x‖ ≤ η
    rw [he]
    calc
      _ ≤ ‖(1-r) • u i‖ + ‖r • u (i+1)‖ := norm_add_le _ _
      _ ≤ (1-r)*ε+r*ε := by
        rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,
          abs_of_nonneg (sub_nonneg.mpr hr.2),abs_of_nonneg hr.1]
        exact add_le_add (mul_le_mul_of_nonneg_left (hNear i (by omega)) (sub_nonneg.mpr hr.2))
          (mul_le_mul_of_nonneg_left (hNear (i+1) (by omega)) hr.1)
      _ = ε := by ring
      _ ≤ η := min_le_left _ _
  have hErr' := glue_lipschitz_errors_over_ordered_partition e t ht.monotone (c/2) (n+1) hErr
  refine ⟨q,hq,fun i hi x hx => hQ i hi 0 x hx,hNorm,fun s hs => ?_⟩
  exact injOn_arc_interpolation_of_small_lipschitz_error p e (Icc (t 0) (t (n+1)))
    (half_lt_self hc) hs hLower hErr'


end WP.Spectral.RelativeGeodesic

end

section

/-! A final small literal vertex phase moves an embedded rail chord
strictly to the opposite side while fixing chosen outer vertices. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000

open Function Metric Set

namespace WP.Spectral.RelativeGeodesic

private theorem rail_escape_lineMap (p q : ℂ) (a b x : ℝ) :
    AffineMap.lineMap p q ((x-a)/(b-a)) = p+(x-a) • ((b-a)⁻¹ • (q-p)) := by
  rw [AffineMap.lineMap_apply_module,smul_smul,div_eq_mul_inv]
  module

/-- An embedded polyline contained in the closed lower side of a rail
can be moved into the strict lower side by one arbitrarily small
vertex phase, with the original fixed tail vertices retained. -/
theorem exists_stable_rail_escape_vertex_phase
    (t : ℕ → ℝ) (ht : StrictMono t) (n : ℕ) (hn : 0 < n)
    (p : ℝ → ℂ) (hp : Continuous p)
    (hInj : InjOn p (Icc (t 0) (t (n+1))))
    (hCell : ∀ i ≤ n, ∀ x ∈ Icc (t i) (t (i+1)),
      p x = AffineMap.lineMap (p (t i)) (p (t (i+1))) ((x-t i)/(t (i+1)-t i)))
    (U : Set ℂ) (hU : IsOpen U) (hPIn : MapsTo p (Icc (t 0) (t (n+1))) U)
    (L : ℂ →L[ℝ] ℝ) (u : ℂ) (hu : 0 < L u) (r : ℝ)
    (hWeak : ∀ x ∈ Icc (t 0) (t (n+1)), L (p x) ≤ r)
    (fixed : Set ℕ) (hFixed : ∀ j ≤ n+1, j ∈ fixed → L (p (t j)) < r)
    {d η : ℝ} (hd : 0 < d) (hη : 0 < η) (hGap : ∀ i ≤ n, d ≤ t (i+1)-t i) :
    ∃ (q : ℝ → ℂ), Continuous q ∧
      (∀ j ≤ n+1, j ∈ fixed → q (t j) = p (t j)) ∧
      (∀ j ≤ n, ∀ x ∈ Icc (t j) (t (j+1)),
        q x = AffineMap.lineMap (q (t j)) (q (t (j+1))) ((x-t j)/(t (j+1)-t j))) ∧
      (∀ x ∈ Icc (t 0) (t (n+1)), L (q x) < r ∧ ‖q x-p x‖ ≤ η) ∧
      ∀ s ∈ Icc (0 : ℝ) 1, let g := fun x => AffineMap.lineMap (p x) (q x) s
        InjOn g (Icc (t 0) (t (n+1))) ∧ MapsTo g (Icc (t 0) (t (n+1))) U ∧
          ∀ j ≤ n, ∀ x ∈ Icc (t j) (t (j+1)),
            g x = AffineMap.lineMap (g (t j)) (g (t (j+1))) ((x-t j)/(t (j+1)-t j)) := by
  classical
  let J := Icc (t 0) (t (n+1))
  let w (j : ℕ) := p (t j)
  have hJ : IsCompact (p '' J) := isCompact_Icc.image hp
  obtain ⟨ρ,hρ,hThick⟩ := hJ.exists_thickening_subset_open hU (mapsTo_iff_image_subset.mp hPIn)
  let δ := min (ρ/2) η
  have hδ : 0 < δ := lt_min (half_pos hρ) hη
  have hδρ : δ < ρ := (min_le_left _ _).trans_lt (half_lt_self hρ)
  have hpRaw (j : ℕ) (hj : j ≤ n) (x : ℝ) (hx : x ∈ Icc (t j) (t (j+1))) :
      p x = w j+(x-t j) • ((t (j+1)-t j)⁻¹ • (w (j+1)-w j)) :=
    (hCell j hj x hx).trans (rail_escape_lineMap _ _ _ _ _)
  obtain ⟨ε,hε,hStable⟩ := exists_stable_vertex_perturbation_of_embedded_polyline
    t ht n hn w p hp hInj hd hδ hGap hpRaw
  let c := ε/(2*(‖u‖+1))
  have hc : 0 < c := by dsimp [c]; positivity
  have hcn : c*‖u‖ ≤ ε := by
    have he : c*(‖u‖+1) = ε/2 := by
      have hne : ‖u‖+1 ≠ 0 := by positivity
      dsimp only [c]
      field_simp
    nlinarith
  let z (j : ℕ) := if j ∈ fixed then w j else w j-c • u
  have hBound (j : ℕ) (_hj : j ≤ n+1) : ‖z j-w j‖ ≤ ε := by
    by_cases h : j ∈ fixed
    · simp [z,h,hε.le]
    have he : z j-w j = -(c • u) := by simp [z,h]
    rw [he,norm_neg,norm_smul,Real.norm_eq_abs,abs_of_pos hc]
    exact hcn
  obtain ⟨q,hq,hQRaw,hNear,hIso⟩ := hStable z hBound
  have hz (j : ℕ) (hj : j ≤ n+1) : L (z j) < r := by
    by_cases h : j ∈ fixed
    · simpa only [z,ite_eq_left h,w] using hFixed j hj h
    rw [show z j=w j-c • u from ite_eq_right h,map_sub,map_smul,smul_eq_mul]
    have hMem : t j ∈ J := ⟨ht.monotone (Nat.zero_le _),ht.monotone hj⟩
    exact (sub_lt_self _ (mul_pos hc hu)).trans_le (hWeak _ hMem)
  have hQz (j : ℕ) (hj : j ≤ n+1) : q (t j) = z j := by
    by_cases hi : j ≤ n
    · rw [hQRaw j hi (t j) ⟨le_rfl,(ht (Nat.lt_succ_self _)).le⟩,sub_self,zero_smul,add_zero]
    have he : j=n+1 := by omega
    subst j
    rw [hQRaw n le_rfl _ ⟨(ht (Nat.lt_succ_self _)).le,le_rfl⟩,smul_smul,
      mul_inv_cancel₀ (sub_ne_zero.mpr (ht (Nat.lt_succ_self _)).ne'),one_smul,add_comm,sub_add_cancel]
  have hQCell (j : ℕ) (hj : j ≤ n) (x : ℝ) (hx : x ∈ Icc (t j) (t (j+1))) :
      q x = AffineMap.lineMap (q (t j)) (q (t (j+1))) ((x-t j)/(t (j+1)-t j)) := by
    rw [hQRaw j hj x hx,hQz j (by omega),hQz (j+1) (by omega),rail_escape_lineMap]
  refine ⟨q,hq,fun j hj hf => (hQz j hj).trans (ite_eq_left hf),hQCell,?_,?_⟩
  · intro x hx
    obtain ⟨j,hj,hx'⟩ := exists_cell_of_finite_parameter_partition t (n+1) (by omega) x hx
    let θ := (x-t j)/(t (j+1)-t j)
    have hh := sub_pos.mpr (ht (Nat.lt_succ_self j))
    have hθ : θ ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg (sub_nonneg.mpr hx'.1) hh.le,
      (div_le_one hh).mpr (sub_le_sub_right hx'.2 _)⟩
    have hhull : q x ∈ segment ℝ (z j) (z (j+1)) := by
      rw [segment_eq_image_lineMap]
      refine ⟨θ,hθ,?_⟩
      rw [hQCell j (by omega) x hx',hQz j (by omega),hQz (j+1) (by omega)]
    exact ⟨(convex_halfSpace_lt L.toLinearMap.isLinear r).segment_subset
      (hz j (by omega)) (hz (j+1) (by omega)) hhull,
      (hNear x hx).trans (min_le_right _ _)⟩
  · intro s hs
    let g (x : ℝ) := AffineMap.lineMap (p x) (q x) s
    have hG (x : ℝ) : g x = p x+s • (q x-p x) := by
      dsimp only [g]
      rw [AffineMap.lineMap_apply_module]
      module
    refine ⟨(hIso s hs).congr (fun x _ => (hG x).symm),?_,?_⟩
    · intro x hx
      apply hThick (ball_subset_thickening (mem_image_of_mem p hx) ρ ?_)
      change dist (g x) (p x) < ρ
      rw [dist_eq_norm,hG,show p x+s • (q x-p x)-p x = s • (q x-p x) by abel,
        norm_smul,Real.norm_eq_abs,abs_of_nonneg hs.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) hs.2).trans_lt ((hNear x hx).trans_lt hδρ)
    · intro j hj x hx
      change g x = AffineMap.lineMap (g (t j)) (g (t (j+1))) _
      rw [hG,hG,hG,hCell j hj x hx,hQCell j hj x hx]
      simp only [AffineMap.lineMap_apply_module,smul_add,smul_sub,smul_smul]
      module


end WP.Spectral.RelativeGeodesic

end
