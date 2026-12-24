import Math.Analysis.PolygonEarMotion
import Math.Analysis.RoundedSecantArc
import Math.Analysis.SmoothPolygonArcFamily
import Math.Analysis.StablePolygonVertexMotion
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Convex.Segment
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Topology.UniformSpace.HeineCantor

/-! Fine original time partitions and anchored general-position secants. -/

section

/-! Literal original times at the two feet are compatible with an
arbitrarily fine partition and two unchanged exterior tail cells. -/

noncomputable section
set_option autoImplicit false

namespace WP.Spectral.RelativeGeodesic

/-- Three independent affine parameter blocks give a common fine grid
through the prescribed original four times. Each exterior block has
more than one cell, and all original parameters remain literal. -/
theorem exists_fine_partition_through_four_original_times {a u v b η : ℝ}
    (hau : a < u) (huv : u < v) (hvb : v < b) (hη : 0 < η) :
    ∃ k : ℕ, 2 < k ∧ ∃ t : ℕ → ℝ, StrictMono t ∧
      t 0 = a ∧ t k = u ∧ t (2*k) = v ∧ t (3*k) = b ∧
      ∃ d > (0 : ℝ), ∀ i < 3*k, d ≤ t (i+1)-t i ∧ t (i+1)-t i < η := by
  let A := u-a
  let B := v-u
  let C := b-v
  have hA : 0 < A := sub_pos.mpr hau
  have hB : 0 < B := sub_pos.mpr huv
  have hC : 0 < C := sub_pos.mpr hvb
  obtain ⟨k,hk⟩ := exists_nat_gt (max (2 : ℝ) (max (A/η) (max (B/η) (C/η))))
  have hk₂ : 2 < k := by exact_mod_cast (le_max_left _ _).trans_lt hk
  have hk₀ : 0 < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  let α := A/(k:ℝ)
  let β := B/(k:ℝ)
  let χ := C/(k:ℝ)
  have ha : 0 < α := div_pos hA hk₀
  have hb : 0 < β := div_pos hB hk₀
  have hc : 0 < χ := div_pos hC hk₀
  have hsA : α < η := by
    change A/(k:ℝ) < η
    apply (div_lt_iff₀ hk₀).2
    rw [mul_comm]
    exact (div_lt_iff₀ hη).1 ((lt_of_le_of_lt (le_max_left _ _) ((le_max_right _ _).trans_lt hk)))
  have hsB : β < η := by
    change B/(k:ℝ) < η
    apply (div_lt_iff₀ hk₀).2
    rw [mul_comm]
    exact (div_lt_iff₀ hη).1 (lt_of_le_of_lt (le_max_left _ _) (lt_of_le_of_lt (le_max_right _ _)
      ((le_max_right _ _).trans_lt hk)))
  have hsC : χ < η := by
    change C/(k:ℝ) < η
    apply (div_lt_iff₀ hk₀).2
    rw [mul_comm]
    exact (div_lt_iff₀ hη).1 (lt_of_le_of_lt (le_max_right _ _) (lt_of_le_of_lt (le_max_right _ _)
      ((le_max_right _ _).trans_lt hk)))
  let t (i : ℕ) : ℝ :=
    if i ≤ k then a+i*α else if i ≤ 2*k then u+(i-k:ℕ)*β else v+(i-2*k:ℕ)*χ
  have ht₀ : t 0=a := by simp [t]
  have ht₁ : t k=u := by
    simp only [t,le_refl,ite_eq_left]
    change a+k*(A/k)=u
    rw [mul_div_cancel₀ _ hk₀.ne']
    dsimp [A]
    ring
  have ht₂ : t (2*k)=v := by
    have hNot : ¬2*k≤k := by omega
    rw [show t (2*k)=u+((2*k-k:ℕ):ℝ)*β from by simp [t,hNot]]
    rw [show 2*k-k=k by omega]
    change u+k*(B/k)=v
    rw [mul_div_cancel₀ _ hk₀.ne']
    dsimp [B]
    ring
  have ht₃ : t (3*k)=b := by
    have hN₁ : ¬3*k≤k := by omega
    have hN₂ : ¬3*k≤2*k := by omega
    rw [show t (3*k)=v+((3*k-2*k:ℕ):ℝ)*χ from by simp [t,hN₁,hN₂]]
    rw [show 3*k-2*k=k by omega]
    change v+k*(C/k)=b
    rw [mul_div_cancel₀ _ hk₀.ne']
    dsimp [C]
    ring
  have hStep (i : ℕ) :
      t (i+1)-t i = if i<k then α else if i<2*k then β else χ := by
    by_cases h₀ : i<k
    · simp only [t,ite_eq_left (by omega : i+1≤k),ite_eq_left h₀.le,ite_eq_left h₀,Nat.cast_succ]
      ring
    by_cases h₁ : i<2*k
    · by_cases he : i=k
      · subst i
        simp only [ht₁,t,ite_eq_right (by omega : ¬k+1≤k),ite_eq_left (by omega : k+1≤2*k),
          ite_eq_right (Nat.lt_irrefl _),ite_eq_left (by omega : k<2*k)]
        rw [show k+1-k=1 by omega,Nat.cast_one,one_mul,add_sub_cancel_left]
      have hx : ¬i≤k := by omega
      have hs : ¬i+1≤k := by omega
      simp only [t,ite_eq_right h₀,ite_eq_right hx,ite_eq_right hs,ite_eq_left h₁,
        ite_eq_left h₁.le,ite_eq_left (by omega : i+1≤2*k)]
      rw [show i+1-k=(i-k)+1 by omega,Nat.cast_succ]
      ring
    by_cases he : i=2*k
    · subst i
      simp only [ht₂,t,ite_eq_right (by omega : ¬2*k+1≤k),ite_eq_right (by omega : ¬2*k+1≤2*k),
        ite_eq_right (by omega : ¬2*k<k),ite_eq_right (Nat.lt_irrefl _)]
      rw [show 2*k+1-2*k=1 by omega,Nat.cast_one,one_mul,add_sub_cancel_left]
    have h₂ : ¬i≤2*k := by omega
    have hs : ¬i+1≤2*k := by omega
    simp only [t,ite_eq_right h₀,ite_eq_right (by omega : ¬i+1≤k),ite_eq_right (by omega : ¬i≤k),
      ite_eq_right h₁,ite_eq_right h₂,ite_eq_right hs]
    rw [show i+1-2*k=(i-2*k)+1 by omega,Nat.cast_succ]
    ring
  let d := min α (min β χ)
  have hd : 0 < d := lt_min ha (lt_min hb hc)
  have hBounds (i : ℕ) : d ≤ t (i+1)-t i ∧ t (i+1)-t i < η := by
    rw [hStep]
    split
    · exact ⟨min_le_left _ _,hsA⟩
    split
    · exact ⟨(min_le_right _ _).trans (min_le_left _ _),hsB⟩
    · exact ⟨(min_le_right _ _).trans (min_le_right _ _),hsC⟩
  exact ⟨k,hk₂,t,strictMono_nat_of_lt_succ (fun i => sub_pos.mp (hd.trans_le (hBounds i).1)),
    ht₀,ht₁,ht₂,ht₃,d,hd,fun i _ => hBounds i⟩


end WP.Spectral.RelativeGeodesic

end

section

/-! A fine secant approximation differs from a smooth arc by an
arbitrarily small Lipschitz error, with the original time parameter. -/

noncomputable section
set_option autoImplicit false

open Set

namespace WP.Spectral.RelativeGeodesic

/-- Every sufficiently short secant has small Lipschitz error over a
compact set of a \(C^1\) real-parameter curve. -/
theorem exists_uniform_secant_lipschitz_error
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (q : ℝ → E) (hq : ContDiff ℝ 1 q) {a b ε : ℝ} (hε : 0 < ε) :
    ∃ δ > (0 : ℝ), ∀ u ∈ Icc a b, ∀ v ∈ Icc a b, u < v → v - u < δ →
      let s := (v - u)⁻¹ • (q v - q u)
      let d : ℝ → E := fun t => q u + (t - u) • s - q t
      ∀ x ∈ Icc u v, ∀ y ∈ Icc u v, ‖d y - d x‖ ≤ ε * |y - x| := by
  have hQ := hq.continuous_deriv_one
  obtain ⟨δ, hδ, hUniform⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hQ.continuousOn) (ε / 3) (by positivity)
  refine ⟨δ, hδ, fun u hu v hv huv hLength => ?_⟩
  let d₀ := deriv q u
  let w := v - u
  let sec := w⁻¹ • (q v - q u)
  let err (t : ℝ) := q u + (t - u) • sec - q t
  have hw : 0 < w := sub_pos.mpr huv
  have hNear (t : ℝ) (ht : t ∈ Icc u v) : ‖deriv q t - d₀‖ ≤ ε / 3 := by
    have hSub : t ∈ Icc a b := ⟨hu.1.trans ht.1, ht.2.trans hv.2⟩
    have hDist : dist t u < δ := by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.1)]
      exact (sub_le_sub_right ht.2 u).trans_lt hLength
    exact le_of_lt (by simpa only [dist_eq_norm] using hUniform t hSub u hu hDist)
  let R (t : ℝ) := q t - (t - u) • d₀
  have hR (t : ℝ) : HasDerivAt R (deriv q t - d₀) t :=
    ((hq.differentiable one_ne_zero t).hasDerivAt).sub (by
      simpa only [id_eq, one_smul] using (((hasDerivAt_id t).sub_const u).smul_const d₀))
  have hBound := norm_image_sub_le_of_norm_deriv_le_segment'
    (fun t _ => (hR t).hasDerivWithinAt)
    (fun t ht => hNear t (Ico_subset_Icc_self ht)) v ⟨huv.le, le_rfl⟩
  have hRdiff : R v - R u = q v - q u - w • d₀ := by
    dsimp only [R, w]
    rw [sub_self, zero_smul, sub_zero]
    abel
  have hSecDiff : sec - d₀ = w⁻¹ • (R v - R u) := by
    rw [hRdiff, smul_sub, smul_smul, inv_mul_cancel₀ hw.ne', one_smul]
  have hSec : ‖sec - d₀‖ ≤ ε / 3 := by
    rw [hSecDiff, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hw)]
    calc
      w⁻¹ * ‖R v - R u‖ ≤ w⁻¹ * (ε / 3 * w) :=
        mul_le_mul_of_nonneg_left hBound (inv_nonneg.mpr hw.le)
      _ = ε / 3 := by rw [mul_left_comm, inv_mul_cancel₀ hw.ne', mul_one]
  have hDeriv (t : ℝ) : HasDerivAt err (sec - deriv q t) t := by
    apply HasDerivAt.sub _ (hq.differentiable one_ne_zero t).hasDerivAt
    simpa only [id_eq, one_smul] using (((hasDerivAt_id t).sub_const u).smul_const sec).const_add (q u)
  have hDerivBound (t : ℝ) (ht : t ∈ Icc u v) : ‖sec - deriv q t‖ ≤ ε := by
    calc
      ‖sec - deriv q t‖ = ‖(sec - d₀) - (deriv q t - d₀)‖ := by rw [sub_sub_sub_cancel_right]
      _ ≤ ‖sec - d₀‖ + ‖deriv q t - d₀‖ := norm_sub_le _ _
      _ ≤ ε := by linarith [hNear t ht]
  change ∀ x ∈ Icc u v, ∀ y ∈ Icc u v, ‖err y - err x‖ ≤ ε * |y - x|
  have hOrder (x : ℝ) (hx : x ∈ Icc u v) (y : ℝ) (hy : y ∈ Icc u v) (hxy : x ≤ y) :
      ‖err y - err x‖ ≤ ε * (y - x) :=
    norm_image_sub_le_of_norm_deriv_le_segment'
      (fun t _ => (hDeriv t).hasDerivWithinAt)
      (fun t ht => hDerivBound t ⟨hx.1.trans ht.1, ht.2.le.trans hy.2⟩) y ⟨hxy, le_rfl⟩
  intro x hx y hy
  rcases le_total x y with hxy | hyx
  · simpa only [abs_of_nonneg (sub_nonneg.mpr hxy)] using hOrder x hx y hy hxy
  · rw [abs_of_nonpos (sub_nonpos.mpr hyx), neg_sub, norm_sub_rev]
    exact hOrder y hy x hx hyx

end WP.Spectral.RelativeGeodesic

end

section

/-! Small Lipschitz perturbations preserve the original compact arc.
This formulation also covers the piecewise affine secant approximation. -/

noncomputable section
set_option autoImplicit false

open Set

namespace WP.Spectral.RelativeGeodesic

/-- A regular simple compact arc has a positive uniform inverse
Lipschitz bound in its original parameter. -/
theorem exists_positive_lower_lipschitz_bound_of_regular_arc
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (q : ℝ → E) {a b : ℝ} (hab : a < b) (hq : ContDiff ℝ 1 q)
    (hInj : InjOn q (Icc a b)) (hReg : ∀ t ∈ Icc a b, deriv q t ≠ 0) :
    ∃ c > (0 : ℝ), ∀ s ∈ Icc a b, ∀ t ∈ Icc a b,
      c * |t - s| ≤ ‖q t - q s‖ := by
  let J := Icc a b
  have hJ : IsCompact J := isCompact_Icc
  have hq' : Continuous (deriv q) := hq.continuous_deriv_one
  obtain ⟨z, hz, hzMin⟩ := hJ.exists_isMinOn (f := fun x => ‖deriv q x‖)
    ⟨a, le_rfl, hab.le⟩ hq'.norm.continuousOn
  let m := ‖deriv q z‖
  have hm : 0 < m := norm_pos_iff.mpr (hReg z hz)
  obtain ⟨δ, hδ, hUniform⟩ := Metric.uniformContinuousOn_iff.mp
    (hJ.uniformContinuousOn_of_continuous hq'.continuousOn) (m / 4) (by positivity)
  let T : Set (ℝ × ℝ) := J ×ˢ J ∩ {xy | δ ≤ dist xy.1 xy.2}
  let D (xy : ℝ × ℝ) := dist (q xy.1) (q xy.2)
  have hT : IsCompact T := (hJ.prod hJ).inter_right
    (isClosed_le continuous_const (continuous_fst.dist continuous_snd))
  have hD : Continuous D := (hq.continuous.comp continuous_fst).dist (hq.continuous.comp continuous_snd)
  have hFar : ∃ η > (0 : ℝ), ∀ xy ∈ T, η ≤ D xy := by
    by_cases he : T.Nonempty
    · obtain ⟨v, hv, hV⟩ := hT.exists_isMinOn he hD.continuousOn
      refine ⟨D v, dist_pos.mpr ?_, hV⟩
      intro h
      have hvE := hInj hv.1.1 hv.1.2 h
      have hDistV : δ ≤ dist v.1 v.2 := hv.2
      exact hδ.not_ge (by simpa only [hvE, dist_self] using hDistV)
    · exact ⟨1, zero_lt_one, fun v hv => False.elim (he ⟨v, hv⟩)⟩
  obtain ⟨η, hη, hDLow⟩ := hFar
  let c := min (m / 2) (η / (b - a))
  have hc : 0 < c := lt_min (half_pos hm) (div_pos hη (sub_pos.mpr hab))
  have hOrdered (s t : ℝ) (hs : s ∈ J) (ht : t ∈ J) (hst : s ≤ t) :
      c * (t - s) ≤ ‖q t - q s‖ := by
    by_cases hF : δ ≤ dist t s
    · have hWidth : t - s ≤ b - a := by linarith [ht.2, hs.1]
      have hC : c ≤ η / (b - a) := min_le_right _ _
      have hDiv : 0 ≤ η / (b - a) := (div_pos hη (sub_pos.mpr hab)).le
      calc
        c * (t - s) ≤ (η / (b - a)) * (t - s) := mul_le_mul_of_nonneg_right hC (sub_nonneg.mpr hst)
        _ ≤ (η / (b - a)) * (b - a) := mul_le_mul_of_nonneg_left hWidth hDiv
        _ = η := div_mul_cancel₀ _ (sub_ne_zero.mpr hab.ne')
        _ ≤ ‖q t - q s‖ := by
          simpa only [D, dist_eq_norm] using hDLow (t, s) ⟨⟨ht, hs⟩, hF⟩
    · have hDist : t - s < δ := by
        simpa only [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hst)] using lt_of_not_ge hF
      let d := deriv q s
      let R (u : ℝ) := q u - (u - s) • d
      have hR (u : ℝ) : HasDerivAt R (deriv q u - d) u :=
        ((hq.differentiable one_ne_zero u).hasDerivAt).sub (by
          simpa only [id_eq, one_smul] using (((hasDerivAt_id u).sub_const s).smul_const d))
      have hBD (u : ℝ) (hu : u ∈ Ico s t) : ‖deriv q u - d‖ ≤ m / 4 := by
        have hU : u ∈ J := ⟨hs.1.trans hu.1, hu.2.le.trans ht.2⟩
        have hUS : dist u s < δ := by
          rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hu.1)]
          exact (sub_lt_sub_right hu.2 s).trans hDist
        exact le_of_lt (by simpa only [dist_eq_norm] using hUniform u hU s hs hUS)
      have hRest := norm_image_sub_le_of_norm_deriv_le_segment'
        (fun u _ => (hR u).hasDerivWithinAt) hBD t ⟨hst, le_rfl⟩
      have hRestEq : R t - R s = (q t - q s) - (t - s) • d := by simp [R]; abel
      rw [hRestEq] at hRest
      have hTri := norm_sub_le (q t - q s) ((q t - q s) - (t - s) • d)
      have hAlgebra : q t - q s - (q t - q s - (t - s) • d) = (t - s) • d := by abel
      rw [hAlgebra, norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hst)] at hTri
      have hM : m ≤ ‖d‖ := hzMin hs
      have hc' : c ≤ m / 2 := min_le_left _ _
      nlinarith [mul_le_mul_of_nonneg_left hM (sub_nonneg.mpr hst),
        mul_le_mul_of_nonneg_right hc' (sub_nonneg.mpr hst)]
  refine ⟨c, hc, ?_⟩
  intro s hs t ht
  rcases le_total s t with hst | hts
  · simpa only [abs_of_nonneg (sub_nonneg.mpr hst)] using hOrdered s t hs ht hst
  · rw [abs_of_nonpos (sub_nonpos.mpr hts), neg_sub, norm_sub_rev]
    exact hOrdered t s ht hs hts

end WP.Spectral.RelativeGeodesic

end

section

/-! Fine secants pass through the exact two old crossing times and
both exterior time margins while preserving simplicity. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000

open Function Set
open scoped ContDiff

namespace WP.Spectral.RelativeGeodesic

/-- A regular embedded arc admits an arbitrarily close embedded secant
approximation with both specified internal times as literal vertices.
The original-to-secant affine interpolation stays embedded. -/
theorem exists_anchored_fine_secants_of_regular_arc
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) (hf : ContDiff ℝ 1 f) {a u v b η mesh : ℝ}
    (hau : a < u) (huv : u < v) (hvb : v < b) (hη : 0 < η) (hMesh : 0 < mesh)
    (hSimple : InjOn f (Icc a b)) (hReg : ∀ x ∈ Icc a b, deriv f x ≠ 0) :
    ∃ k : ℕ, 2 < k ∧ ∃ (t : ℕ → ℝ) (p : ℝ → E) (d : ℝ),
      0 < d ∧ StrictMono t ∧ t 0 = a ∧ t k = u ∧ t (2*k) = v ∧ t (3*k) = b ∧
      (∀ i < 3*k, d ≤ t (i+1)-t i ∧ t (i+1)-t i < mesh) ∧
      Continuous p ∧ p a = f a ∧ p b = f b ∧
      (∀ i < 3*k, ∀ x ∈ Icc (t i) (t (i+1)), p x =
        f (t i)+(x-t i) • ((t (i+1)-t i)⁻¹ • (f (t (i+1))-f (t i)))) ∧
      (∀ x ∈ Icc a b, ‖p x-f x‖ ≤ η) ∧
      ∀ s ∈ Icc (0 : ℝ) 1, InjOn (fun x => f x+s • (p x-f x)) (Icc a b) := by
  have hab : a < b := hau.trans (huv.trans hvb)
  obtain ⟨c,hc,hBound⟩ := exists_positive_lower_lipschitz_bound_of_regular_arc f hab hf hSimple hReg
  let L := min (c/2) (η/(b-a+1))
  have hW : 0 < b-a+1 := by linarith
  have hL : 0 < L := lt_min (half_pos hc) (div_pos hη hW)
  obtain ⟨δ,hδ,hApprox⟩ := exists_uniform_secant_lipschitz_error f hf (a := a) (b := b) hL
  obtain ⟨k,hk,t,ht,htA,htU,htV,htB,d,hd,hGap⟩ :=
    exists_fine_partition_through_four_original_times hau huv hvb (lt_min hδ hMesh)
  let n := 3*k-1
  have hn : n+1=3*k := by dsimp [n]; omega
  obtain ⟨Q,hQ,_,_,hQCells⟩ :=
    exists_continuous_parametric_polyline t ht (fun i _ => f (t i)) (fun _ => continuous_const) n
  let p (x : ℝ) := Q (0,x)
  have hp : Continuous p := hQ.comp (continuous_const.prodMk continuous_id)
  have hCells (i : ℕ) (hi : i < 3*k) (x : ℝ) (hx : x ∈ Icc (t i) (t (i+1))) :
      p x = f (t i)+(x-t i) • ((t (i+1)-t i)⁻¹ • (f (t (i+1))-f (t i))) :=
    hQCells i (by omega) 0 x hx
  have hpa : p a=f a := by
    rw [←htA,hCells 0 (by omega) _ ⟨le_rfl,(ht (Nat.lt_succ_self _)).le⟩,sub_self,zero_smul,add_zero]
  have hpb : p b=f b := by
    have hTime : t (n+1) = b := hn ▸ htB
    rw [←hTime,hCells n (by omega) _ ⟨(ht (Nat.lt_succ_self _)).le,le_rfl⟩,smul_smul,
      mul_inv_cancel₀ (sub_ne_zero.mpr (ht (Nat.lt_succ_self _)).ne'),one_smul,add_comm,sub_add_cancel]
  let err (x : ℝ) := p x-f x
  have hLocal (i : ℕ) (hi : i < 3*k) (x : ℝ) (hx : x ∈ Icc (t i) (t (i+1)))
      (y : ℝ) (hy : y ∈ Icc (t i) (t (i+1))) : ‖err y-err x‖ ≤ L*|y-x| := by
    have hi₀ : t i ∈ Icc a b := by
      rw [←htA,←htB]
      exact ⟨ht.monotone (Nat.zero_le _),ht.monotone hi.le⟩
    have hi₁ : t (i+1) ∈ Icc a b := by
      rw [←htA,←htB]
      exact ⟨ht.monotone (Nat.zero_le _),ht.monotone hi⟩
    have hLδ := (hGap i hi).2.trans_le (min_le_left δ mesh)
    have h := hApprox (t i) hi₀ (t (i+1)) hi₁ (ht (Nat.lt_succ_self _)) hLδ x hx y hy
    dsimp only [err]
    rw [hCells i hi x hx,hCells i hi y hy]
    exact h
  have hErr : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, ‖err y-err x‖ ≤ L*|y-x| := by
    rw [←htA,←htB]
    exact glue_lipschitz_errors_over_ordered_partition err t ht.monotone L (3*k) hLocal
  refine ⟨k,hk,t,p,d,hd,ht,htA,htU,htV,htB,fun i hi => ⟨(hGap i hi).1,
    (hGap i hi).2.trans_le (min_le_right δ mesh)⟩,hp,hpa,hpb,hCells,?_,?_⟩
  · intro x hx
    have h0 : err a=0 := sub_eq_zero.mpr hpa
    have h := hErr a ⟨le_rfl,hab.le⟩ x hx
    rw [h0,sub_zero,abs_of_nonneg (sub_nonneg.mpr hx.1)] at h
    calc
      ‖p x-f x‖ ≤ L*(x-a) := h
      _ ≤ (η/(b-a+1))*(x-a) := mul_le_mul_of_nonneg_right (min_le_right _ _) (sub_nonneg.mpr hx.1)
      _ ≤ (η/(b-a+1))*(b-a+1) := mul_le_mul_of_nonneg_left (by linarith [hx.2]) (div_nonneg hη.le hW.le)
      _ = η := div_mul_cancel₀ _ hW.ne'
  · intro s hs
    exact injOn_arc_interpolation_of_small_lipschitz_error f err (Icc a b)
      ((min_le_left _ _).trans_lt (half_lt_self hc)) hs hBound hErr


end WP.Spectral.RelativeGeodesic

end

section

/-! Finite planar line avoidance near prescribed polygon vertices. -/

noncomputable section
set_option autoImplicit false

open Metric Set

namespace WP.Spectral.RelativeGeodesic

private theorem open_off_polygon_line (p q : ℂ) :
    IsOpen {z : ℂ | cornerDet (q-p) (z-p) ≠ 0} := by
  let u := q-p
  have h : Continuous (fun z : ℂ => cornerDet u (z-p)) :=
    (continuous_const.mul (Complex.continuous_im.comp (continuous_id.sub continuous_const))).sub
      (continuous_const.mul (Complex.continuous_re.comp (continuous_id.sub continuous_const)))
  exact (isClosed_eq h continuous_const).isOpen_compl

private theorem dense_off_polygon_line {p q : ℂ} (hpq : p ≠ q) :
    Dense {z : ℂ | cornerDet (q-p) (z-p) ≠ 0} := by
  refine Metric.dense_iff.mpr fun x r hr => ?_
  let u := q-p
  have hu : u ≠ 0 := sub_ne_zero.mpr hpq.symm
  by_cases hx : cornerDet u (x-p) = 0
  · let d := r / (‖u‖ + 1)
    have hd : 0 < d := div_pos hr (by positivity)
    let z := x + (d : ℂ) * (u * Complex.I)
    have hBall : z ∈ ball x r := by
      rw [mem_ball, dist_eq_norm]
      change ‖x + (d : ℂ) * (u * Complex.I) - x‖ < r
      rw [add_sub_cancel_left, norm_mul, norm_mul, Complex.norm_real, Complex.norm_I, mul_one,
        Real.norm_eq_abs, abs_of_pos hd]
      calc
        d * ‖u‖ < d * (‖u‖ + 1) := mul_lt_mul_of_pos_left (lt_add_one _) hd
        _ = r := div_mul_cancel₀ _ (by positivity : ‖u‖ + 1 ≠ 0)
    have hU : 0 < u.re^2 + u.im^2 := by
      by_contra! h
      have hr₀ : u.re = 0 := by nlinarith [sq_nonneg u.re, sq_nonneg u.im]
      have hi₀ : u.im = 0 := by nlinarith [sq_nonneg u.re, sq_nonneg u.im]
      exact hu (Complex.ext (by simpa using hr₀) (by simpa using hi₀))
    refine ⟨z, hBall, ?_⟩
    change cornerDet u (z-p) ≠ 0
    have hDet : cornerDet u (z-p) = cornerDet u (x-p) + d * (u.re^2 + u.im^2) := by
      simp only [cornerDet, z, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
        Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
      ring
    rw [hDet, hx, zero_add]
    exact (mul_pos hd hU).ne'
  · exact ⟨x, mem_ball_self hr, hx⟩

/-- Every nonempty open disk contains a possible new vertex avoiding
all pairwise lines through the already selected distinct points. -/
theorem exists_new_polygon_vertex_outside_finite_lines
    (S : Finset ℂ) (x : ℂ) {r : ℝ} (hr : 0 < r) :
    ∃ z ∈ ball x r, ∀ p ∈ S, ∀ q ∈ S, p ≠ q → cornerDet (q-p) (z-p) ≠ 0 := by
  classical
  let pairs := (S ×ˢ S).filter fun q : ℂ × ℂ => q.1 ≠ q.2
  let A (i : pairs) : Set ℂ := {z | cornerDet (i.val.2-i.val.1) (z-i.val.1) ≠ 0}
  have hA (i : pairs) : IsOpen (A i) := open_off_polygon_line _ _
  have hdA (i : pairs) : Dense (A i) := dense_off_polygon_line (Finset.mem_filter.mp i.prop).2
  have hD : Dense (⋂ i, A i) := dense_iInter_of_isOpen hA hdA
  obtain ⟨z, hz, hAz⟩ := Metric.dense_iff.mp hD x r hr
  refine ⟨z, hz, fun p hp q hq hNe => ?_⟩
  let i : pairs := ⟨(p,q), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hp,hq⟩, hNe⟩⟩
  exact (mem_iInter.mp hAz) i

/-- If there are two anchored distinct vertices, the new vertex also
avoids every old vertex. -/
theorem exists_distinct_new_polygon_vertex_outside_finite_lines
    (S : Finset ℂ) (p q : ℂ) (hp : p ∈ S) (hq : q ∈ S) (hpq : p ≠ q)
    (x : ℂ) {r : ℝ} (hr : 0 < r) :
    ∃ z ∈ ball x r, z ∉ S ∧
      ∀ a ∈ S, ∀ b ∈ S, a ≠ b → cornerDet (b-a) (z-a) ≠ 0 := by
  obtain ⟨z,hz,hAvoid⟩ := exists_new_polygon_vertex_outside_finite_lines S x hr
  refine ⟨z,hz,?_,hAvoid⟩
  intro hzS
  by_cases h : z = p
  · have H := hAvoid z hzS q hq (h.trans_ne hpq)
    exact H (by simp [cornerDet])
  · have H := hAvoid z hzS p hp h
    exact H (by simp [cornerDet])


end WP.Spectral.RelativeGeodesic

end

section

/-! Finite general-position polygon vertices with two prescribed anchors. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000

open Metric Set

namespace WP.Spectral.RelativeGeodesic

private theorem polygon_affine_det_swap_left (a b c : ℂ) :
    cornerDet (a-b) (c-b) = -cornerDet (b-a) (c-a) := by
  simp only [cornerDet, Complex.sub_re, Complex.sub_im]
  ring

private theorem polygon_affine_det_swap_right (a b c : ℂ) :
    cornerDet (c-a) (b-a) = -cornerDet (b-a) (c-a) := by
  simp only [cornerDet, Complex.sub_re, Complex.sub_im]
  ring

/-- Two anchors can be retained while choosing every additional vertex
from its prescribed nonempty open neighborhood. The resulting finite
array has distinct vertices and no collinear triple. -/
theorem exists_anchored_generic_vertex_array
    (U : ℕ → Set ℂ) (hU : ∀ i, IsOpen (U i)) (hNonempty : ∀ i, (U i).Nonempty)
    (a b : ℂ) (hab : a ≠ b) (ha : a ∈ U 0) (hb : b ∈ U 1) (m : ℕ) :
    ∃ w : ℕ → ℂ, w 0 = a ∧ w 1 = b ∧
      (∀ i < m + 2, w i ∈ U i) ∧ InjOn w (Iio (m + 2)) ∧
      ∀ i j k : ℕ, i < m + 2 → j < m + 2 → k < m + 2 → i ≠ j → j ≠ k → i ≠ k →
        cornerDet (w j - w i) (w k - w i) ≠ 0 := by
  classical
  have hOrdered (m : ℕ) : ∃ w : ℕ → ℂ, w 0 = a ∧ w 1 = b ∧
      (∀ i < m + 2, w i ∈ U i) ∧ InjOn w (Iio (m + 2)) ∧
      ∀ i j k : ℕ, i < j → j < k → k < m + 2 →
        cornerDet (w j - w i) (w k - w i) ≠ 0 := by
    induction m with
    | zero =>
      let w (i : ℕ) := if i = 0 then a else b
      refine ⟨w, by simp [w], by simp [w], ?_, ?_, ?_⟩
      · intro i hi
        have h : i = 0 ∨ i = 1 := by omega
        rcases h with rfl | rfl
        · simpa [w] using ha
        · simpa [w] using hb
      · intro i hi j hj hEq
        change i < 2 at hi
        change j < 2 at hj
        have h₁ : i = 0 ∨ i = 1 := by omega
        have h₂ : j = 0 ∨ j = 1 := by omega
        rcases h₁ with rfl | rfl <;> rcases h₂ with rfl | rfl
        · rfl
        · exact (hab (by simpa [w] using hEq)).elim
        · exact (hab (by simpa [w] using hEq.symm)).elim
        · rfl
      · intro i j k hij hjk hk
        omega
    | succ m ih =>
      obtain ⟨w,hwa,hwb,hSub,hInj,hTriple⟩ := ih
      let n := m + 2
      let S := (Finset.range n).image w
      have hS (i : ℕ) (hi : i < n) : w i ∈ S := Finset.mem_image_of_mem w (Finset.mem_range.mpr hi)
      have hae : a ∈ S := hwa ▸ hS 0 (by dsimp only [n]; omega)
      have hbe : b ∈ S := hwb ▸ hS 1 (by dsimp only [n]; omega)
      obtain ⟨x,hx⟩ := hNonempty n
      obtain ⟨r,hr,hBall⟩ := Metric.isOpen_iff.mp (hU n) x hx
      obtain ⟨z,hz,hNew,hAway⟩ := exists_distinct_new_polygon_vertex_outside_finite_lines S a b hae hbe hab x hr
      let v (i : ℕ) := if i = n then z else w i
      have hOld (i : ℕ) (hi : i < n) : v i = w i := by simp [v, hi.ne]
      have hvn : v n = z := by simp [v]
      have hV0 : v 0 = a := (hOld 0 (by dsimp only [n]; omega)).trans hwa
      have hV1 : v 1 = b := (hOld 1 (by dsimp only [n]; omega)).trans hwb
      refine ⟨v,hV0,hV1,?_,?_,?_⟩
      · intro i hi
        by_cases h : i = n
        · subst i
          rw [hvn]
          exact hBall hz
        have hi' : i < n := by dsimp only [n] at *; omega
        rw [hOld i hi']
        exact hSub i hi'
      · intro i hi j hj hEq
        change i < m + 1 + 2 at hi
        change j < m + 1 + 2 at hj
        by_cases hi' : i = n
        · subst i
          by_cases hj' : j = n
          · exact hj'.symm
          have hJn : j < n := by dsimp only [n] at *; omega
          rw [hvn,hOld j hJn] at hEq
          exact (hNew (hEq.symm ▸ hS j hJn)).elim
        by_cases hj' : j = n
        · subst j
          have hIn : i < n := by dsimp only [n] at *; omega
          rw [hOld i hIn,hvn] at hEq
          exact (hNew (hEq ▸ hS i hIn)).elim
        have hi'' : i < n := by dsimp only [n] at *; omega
        have hj'' : j < n := by dsimp only [n] at *; omega
        rw [hOld i hi'',hOld j hj''] at hEq
        exact hInj hi'' hj'' hEq
      · intro i j k hij hjk hk
        by_cases h : k = n
        · subst k
          have hi := hij.trans hjk
          rw [hOld i hi,hOld j hjk,hvn]
          exact hAway (w i) (hS i hi) (w j) (hS j hjk)
            (fun he => hij.ne (hInj hi hjk he))
        have hk' : k < n := by dsimp only [n] at *; omega
        rw [hOld i (hij.trans (hjk.trans hk')),hOld j (hjk.trans hk'),hOld k hk']
        exact hTriple i j k hij hjk hk'
  obtain ⟨w,h₀,h₁,hU',hInj,hOrd⟩ := hOrdered m
  refine ⟨w,h₀,h₁,hU',hInj,?_⟩
  intro i j k hi hj hk hij hjk hik
  rcases lt_or_gt_of_ne hij with hIJ | hJI
  · rcases lt_or_gt_of_ne hjk with hJK | hKJ
    · exact hOrd i j k hIJ hJK hk
    · rcases lt_or_gt_of_ne hik with hIK | hKI
      · rw [polygon_affine_det_swap_right (w i) (w k) (w j), neg_ne_zero]
        exact hOrd i k j hIK hKJ hj
      · rw [polygon_affine_det_swap_right (w i) (w k) (w j),
          polygon_affine_det_swap_left (w k) (w i) (w j), neg_neg]
        exact hOrd k i j hKI hIJ hj
  · rcases lt_or_gt_of_ne hik with hIK | hKI
    · rw [polygon_affine_det_swap_left (w j) (w i) (w k), neg_ne_zero]
      exact hOrd j i k hJI hIK hk
    · rcases lt_or_gt_of_ne hjk with hJK | hKJ
      · rw [polygon_affine_det_swap_left (w j) (w i) (w k),
          polygon_affine_det_swap_right (w j) (w k) (w i), neg_neg]
        exact hOrd j k i hJK hKI hi
      · rw [polygon_affine_det_swap_left (w j) (w i) (w k),
          polygon_affine_det_swap_right (w j) (w k) (w i),
          polygon_affine_det_swap_left (w k) (w j) (w i), neg_neg, neg_ne_zero]
        exact hOrd k j i hKJ hJI hi


end WP.Spectral.RelativeGeodesic

end

section

/-! Move only the vertices between the actual two selected feet into
general position, keeping both anchors and every original outer sample. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000

open Function Metric Set

namespace WP.Spectral.RelativeGeodesic

/-- Small changes in designated open neighborhoods give general
position for the active vertices of the original embedded polyline.
Their two prescribed endpoints and the exterior vertex array are fixed. -/
theorem exists_stable_general_position_perturbation_of_anchored_subpolygon
    (t : ℕ → ℝ) (ht : StrictMono t) (n : ℕ) (hn : 0 < n)
    (k m : ℕ) (hEnd : k+m+2 ≤ n+1)
    (w : ℕ → ℂ) (p : ℝ → ℂ) (hp : Continuous p)
    (hInj : InjOn p (Icc (t 0) (t (n+1))))
    {d η ε₀ : ℝ} (hd : 0 < d) (hη : 0 < η) (hε₀ : 0 < ε₀)
    (hGap : ∀ i ≤ n, d ≤ t (i+1)-t i)
    (hP : ∀ i ≤ n, ∀ x ∈ Icc (t i) (t (i+1)),
      p x = w i+(x-t i) • ((t (i+1)-t i)⁻¹ • (w (i+1)-w i)))
    (U : ℕ → Set ℂ) (hU : ∀ i, IsOpen (U i)) (hOld : ∀ i, w i ∈ U i) :
    ∃ (z : ℕ → ℂ) (q : ℝ → ℂ),
      (∀ i, i ≤ k ∨ k+m+2 ≤ i → z i = w i) ∧
      (∀ i ≤ n+1, z i ∈ U i ∧ ‖z i-w i‖ ≤ ε₀) ∧
      (∀ i j ℓ : ℕ, i ≤ m+2 → j ≤ m+2 → ℓ ≤ m+2 → i≠j → j≠ℓ → i≠ℓ →
        cornerDet (z (k+j)-z (k+i)) (z (k+ℓ)-z (k+i)) ≠ 0) ∧
      Continuous q ∧
      (∀ i ≤ n, ∀ x ∈ Icc (t i) (t (i+1)),
        q x = z i+(x-t i) • ((t (i+1)-t i)⁻¹ • (z (i+1)-z i))) ∧
      (∀ x ∈ Icc (t 0) (t (n+1)), ‖q x-p x‖ ≤ η) ∧
      ∀ s ∈ Icc (0 : ℝ) 1, InjOn (fun x => p x+s • (q x-p x)) (Icc (t 0) (t (n+1))) := by
  have hEval (i : ℕ) (hi : i ≤ n+1) : p (t i) = w i := by
    by_cases hi' : i ≤ n
    · rw [hP i hi' (t i) ⟨le_rfl,(ht (Nat.lt_succ_self _)).le⟩,sub_self,zero_smul,add_zero]
    have he : i=n+1 := by omega
    subst i
    rw [hP n le_rfl (t (n+1)) ⟨(ht (Nat.lt_succ_self _)).le,le_rfl⟩,smul_smul,
      mul_inv_cancel₀ (sub_ne_zero.mpr (ht (Nat.lt_succ_self _)).ne'),one_smul,add_comm,sub_add_cancel]
  have hJ (i : ℕ) (hi : i ≤ n+1) : t i ∈ Icc (t 0) (t (n+1)) :=
    ⟨ht.monotone (Nat.zero_le _),ht.monotone hi⟩
  have hEnds : w k ≠ w (k+m+2) := by
    intro he
    have h₀ := hEval k (by omega)
    have h₁ := hEval (k+m+2) hEnd
    exact (ht (show k<k+m+2 by omega)).ne
      (hInj (hJ k (by omega)) (hJ (k+m+2) hEnd) (h₀.trans (he.trans h₁.symm)))
  obtain ⟨ε,hε,hStable⟩ :=
    exists_stable_vertex_perturbation_of_embedded_polyline t ht n hn w p hp hInj hd hη hGap hP
  let ρ := min ε₀ ε
  have hρ : 0 < ρ := lt_min hε₀ hε
  let old (i : ℕ) := if i=0 then 0 else if i=1 then m+2 else i-1
  let V (i : ℕ) := U (k+old i) ∩ ball (w (k+old i)) ρ
  have hV (i : ℕ) : IsOpen (V i) := (hU _).inter isOpen_ball
  have hV' (i : ℕ) : (V i).Nonempty := ⟨w (k+old i),hOld _,mem_ball_self hρ⟩
  have hV₀ : w k ∈ V 0 := by simp [V,old,hOld,mem_ball_self hρ]
  have hV₁ : w (k+m+2) ∈ V 1 := by
    simp [V,old,hOld,mem_ball_self hρ,Nat.add_assoc]
  obtain ⟨W,hW₀,hW₁,hWP,_,hGP⟩ :=
    exists_anchored_generic_vertex_array V hV hV' (w k) (w (k+m+2)) hEnds hV₀ hV₁ (m+1)
  let idx (i : ℕ) := if i=0 then 0 else if i=m+2 then 1 else i+1
  have hIdx (i : ℕ) (hi : i ≤ m+2) : idx i < m+1+2 := by
    dsimp [idx]
    split
    · omega
    split <;> omega
  have hRev (i : ℕ) (hi : i ≤ m+2) : old (idx i) = i := by
    dsimp only [old,idx]
    by_cases hi₀ : i=0
    · simp [hi₀]
    by_cases hi₁ : i=m+2
    · subst i
      simp (config := { decide := true })
    simp [hi₀,hi₁]
  let z (i : ℕ) := if k ≤ i ∧ i ≤ k+m+2 then W (idx (i-k)) else w i
  have hZ (i : ℕ) (hi : i ≤ m+2) : z (k+i) = W (idx i) := by
    change (if k≤k+i ∧ k+i≤k+m+2 then W (idx (k+i-k)) else w (k+i)) = _
    rw [ite_eq_left (by omega),Nat.add_sub_cancel_left]
  have hFix (i : ℕ) (hi : i ≤ k ∨ k+m+2 ≤ i) : z i=w i := by
    by_cases hz : k ≤ i ∧ i ≤ k+m+2
    · rcases hi with h | h
      · have he : i=k := le_antisymm h hz.1
        subst i
        have h := hZ 0 (by omega)
        rw [Nat.add_zero] at h
        exact h.trans hW₀
      · have he : i=k+(m+2) := by omega
        subst i
        exact (hZ (m+2) le_rfl).trans (by
          dsimp only [idx]
          rw [ite_eq_right (by omega : m+2≠0),ite_eq_left rfl,hW₁,Nat.add_assoc])
    exact ite_eq_right hz
  have hPos (i : ℕ) (hi : i ≤ n+1) : z i ∈ U i ∧ ‖z i-w i‖ ≤ ρ := by
    by_cases hz : k ≤ i ∧ i ≤ k+m+2
    · let j := i-k
      have he : k+j=i := Nat.add_sub_of_le hz.1
      have hj : j ≤ m+2 := by dsimp [j]; omega
      have h := hWP (idx j) (hIdx j hj)
      change W (idx j) ∈ U (k+old (idx j)) ∩ ball (w (k+old (idx j))) ρ at h
      rw [hRev j hj,←hZ j hj,he] at h
      exact ⟨h.1,(by simpa only [mem_ball,dist_eq_norm] using h.2 : ‖z i-w i‖ < ρ).le⟩
    have he : z i=w i := ite_eq_right hz
    simp [he,hOld,hρ.le]
  obtain ⟨q,hq,hQ,hClose,hTrack⟩ := hStable z (fun i hi => (hPos i hi).2.trans (min_le_right _ _))
  refine ⟨z,q,hFix,fun i hi => ⟨(hPos i hi).1,(hPos i hi).2.trans (min_le_left _ _)⟩,?_,hq,hQ,hClose,hTrack⟩
  intro i j l hi hj hl hij hjl hil
  have hneq (a b : ℕ) (ha : a ≤ m+2) (hb : b ≤ m+2) (hn : a≠b) : idx a ≠ idx b :=
    fun he => hn ((hRev a ha).symm.trans ((congrArg old he).trans (hRev b hb)))
  rw [hZ i hi,hZ j hj,hZ l hl]
  exact hGP _ _ _ (hIdx i hi) (hIdx j hj) (hIdx l hl) (hneq i j hi hj hij)
    (hneq j l hj hl hjl) (hneq i l hi hl hil)


end WP.Spectral.RelativeGeodesic

end

section

/-! Original C1 velocity control persists under a sufficiently small
general-position perturbation of the prescribed original vertices. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000

open Set
open scoped ContDiff

namespace WP.Spectral.RelativeGeodesic

/-- Choose a common time mesh so that both incident perturbed secants
of any rounded vertex stay near the derivative of the original arc. -/
theorem exists_mesh_of_nearby_perturbed_secant_velocities
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (q : ℝ → E) (hq : ContDiff ℝ 1 q) {a b η : ℝ} (hη : 0 < η) :
    ∃ μ > (0 : ℝ), ∀ (t : ℕ → ℝ) (n : ℕ), StrictMono t → t 0=a → t (n+1)=b →
      ∀ (d r : ℝ), 0 < d → 0 < r → 8*r < d →
        (∀ i ≤ n, d ≤ t (i+1)-t i ∧ t (i+1)-t i < μ) →
        ∀ w : ℕ → E, (∀ i ≤ n+1, ‖w i-q (t i)‖ ≤ d*η/4) →
        ∀ i ≤ n, ∀ x ∈ Icc a b, x ∈ Icc (t i-r) (t (i+1)+r) →
          ‖(t (i+1)-t i)⁻¹ • (w (i+1)-w i)-deriv q x‖ ≤ η := by
  obtain ⟨δ,hδ,hSec⟩ := exists_uniform_secant_velocity_near q hq (a := a) (b := b) (half_pos hη)
  refine ⟨δ/2,half_pos hδ,?_⟩
  intro t n ht hA hB d r hd hr hSmall hGap w hNear i hi x hx hx'
  have hMem (j : ℕ) (hj : j ≤ n+1) : t j ∈ Icc a b := by
    rw [←hA,←hB]
    exact ⟨ht.monotone (Nat.zero_le _),ht.monotone hj⟩
  have hD : 0 < t (i+1)-t i := sub_pos.mpr (ht (Nat.lt_succ_self i))
  have hGap₀ := (hGap i hi).1
  have hGap₁ := (hGap i hi).2
  have hDist₀ : |t i-x| < δ := by
    rw [abs_lt]
    constructor <;> linarith [hx'.1,hx'.2]
  have hDist₁ : |t (i+1)-x| < δ := by
    rw [abs_lt]
    constructor <;> linarith [hx'.1,hx'.2]
  have hOrig := hSec (t i) (hMem i (by omega)) (t (i+1)) (hMem (i+1) (by omega))
    x hx (ht (Nat.lt_succ_self i)) hDist₀ hDist₁
  let v (u : ℕ → E) := (t (i+1)-t i)⁻¹ • (u (i+1)-u i)
  let old : ℕ → E := q ∘ t
  have he : v w-v old = (t (i+1)-t i)⁻¹ • ((w (i+1)-q (t (i+1)))-(w i-q (t i))) := by
    dsimp [v,old]
    module
  have hPerturb : ‖v w-v old‖ ≤ η/2 := by
    have hΔ : ‖(w (i+1)-q (t (i+1)))-(w i-q (t i))‖ ≤ d*η/2 := by
      apply (norm_sub_le _ _).trans
      linarith [hNear i (by omega),hNear (i+1) (by omega)]
    rw [he,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hD)]
    calc
      _ ≤ (t (i+1)-t i)⁻¹*(d*η/2) := mul_le_mul_of_nonneg_left hΔ (inv_nonneg.mpr hD.le)
      _ ≤ (t (i+1)-t i)⁻¹*((t (i+1)-t i)*(η/2)) :=
        mul_le_mul_of_nonneg_left (by linarith [mul_le_mul_of_nonneg_right hGap₀ (half_pos hη).le])
          (inv_nonneg.mpr hD.le)
      _ = η/2 := by rw [←mul_assoc,inv_mul_cancel₀ hD.ne',one_mul]
  change ‖v w-deriv q x‖ ≤ η
  have hOrig' : ‖v old-deriv q x‖ ≤ η/2 := hOrig
  rw [show v w-deriv q x = (v w-v old)+(v old-deriv q x) by abel]
  exact (norm_add_le _ _).trans (by linarith)


end WP.Spectral.RelativeGeodesic

end
