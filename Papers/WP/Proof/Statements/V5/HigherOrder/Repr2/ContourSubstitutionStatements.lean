import Mathlib
import VersoBlueprint.Attribute

/-! Explicit oriented finite-arc integrals. The homotopy is only continuous in
its deformation parameter; each oriented arc remains C1 in its own parameter.
The local conformal image circle has its actual integral winding index one. -/
noncomputable section
open Set MeasureTheory
open scoped BigOperators
namespace WP.V5.Task2.HigherOrder.Repr2

/-- Increasing t from zero to one fixes the orientation of each actual arc. -/
def orientedArcIntegral (γ : ℝ → ℂ) (f : ℂ → ℂ) : ℂ :=
  ∫ t : ℝ in (0)..1, f (γ t)*deriv γ t

def finiteContourIntegral {N : ℕ} (γ : Fin N → ℝ → ℂ) (f : ℂ → ℂ) : ℂ :=
  ∑ i, orientedArcIntegral (γ i) f

/-- The standard positively oriented circle, parameterized once. -/
def positiveCircle (r : ℝ) (t : ℝ) : ℂ :=
  (r:ℂ)*Complex.exp (Complex.I*((2*Real.pi*t:ℝ):ℂ))

/-- Integral index is an actual finite contour integral, not a supplied winding value. -/
def integralWindingIndex (γ : ℝ → ℂ) : ℂ :=
  orientedArcIntegral γ (fun z => z⁻¹)/(2*(Real.pi:ℂ)*Complex.I)

namespace ArcProof

open Filter Metric
open scoped Topology
local notation "J" => Icc (0 : ℝ) 1

private theorem differentiable_arc {γ : ℝ → ℂ} (hγ : ContDiffOn ℝ 1 γ J)
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) : DifferentiableAt ℝ γ t :=
  (hγ.differentiableOn one_ne_zero).differentiableAt (Icc_mem_nhds ht.1 ht.2)

private theorem integrable_arc {γ : ℝ → ℂ} {f : ℂ → ℂ}
    (hγ : ContDiffOn ℝ 1 γ J) (hf : ContinuousOn (f ∘ γ) J) :
    IntervalIntegrable (fun t => f (γ t) * deriv γ t) volume 0 1 := by
  refine (ContinuousOn.intervalIntegrable_of_Icc zero_le_one
    (hf.mul (hγ.continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one) le_rfl))).congr_ae ?_
  rw [uIoc_of_le zero_le_one, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  change f (γ t) * derivWithin γ J t = f (γ t) * deriv γ t
  rw [derivWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2)]

private theorem substitute {γ : ℝ → ℂ} {Z f : ℂ → ℂ} {U : Set ℂ}
    (hU : IsOpen U) (hγ : ContDiffOn ℝ 1 γ J) (hm : MapsTo γ J U) (hZ : AnalyticOnNhd ℂ Z U)
    (hf : ContinuousOn f (Z '' (γ '' J))) :
    IntervalIntegrable (fun t : ℝ => f (Z (γ t))*deriv (Z ∘ γ) t) volume 0 1 ∧
    IntervalIntegrable (fun t : ℝ => f (Z (γ t))*deriv Z (γ t)*deriv γ t) volume 0 1 ∧
    orientedArcIntegral (Z ∘ γ) f =
      orientedArcIntegral γ (fun z => f (Z z)*deriv Z z) := by
  have hc : ContDiffOn ℝ 1 (Z ∘ γ) J :=
    ((hZ.contDiffOn (n := 1) hU.uniqueDiffOn).restrict_scalars ℝ).comp hγ hm
  have hf' : ContinuousOn (f ∘ (Z ∘ γ)) J :=
    hf.comp hc.continuousOn (fun t ht => ⟨γ t, ⟨t, ht, rfl⟩, rfl⟩)
  refine ⟨integrable_arc hc hf', integrable_arc (f := fun z => f (Z z) * deriv Z z)
    hγ (hf'.mul (hZ.deriv.continuousOn.comp hγ.continuousOn hm)), ?_⟩
  apply intervalIntegral.integral_congr_uIoo
  rw [uIoo_of_le zero_le_one]
  intro t ht
  have hd := (hZ (γ t) (hm (Ioo_subset_Icc_self ht))).differentiableAt
  change f ((Z ∘ γ) t) * deriv (Z ∘ γ) t = f (Z (γ t)) * deriv Z (γ t) * deriv γ t
  rw [(hd.hasDerivAt.comp t (differentiable_arc hγ ht).hasDerivAt).deriv,
    Function.comp_apply, mul_assoc]

private theorem disks {D : Set ℂ} {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f D) (r : ℝ) :
    ∃ P : ℂ → ℂ → ℂ, ∀ x, ball x r ⊆ D → ∀ z ∈ ball x r, HasDerivAt (P x) (f z) z := by
  have H : ∀ x : ℂ, ∃ p, ball x r ⊆ D → ∀ z ∈ ball x r, HasDerivAt p (f z) z := by
    intro x
    by_cases hx : ball x r ⊆ D
    · obtain ⟨p,hp⟩ := (hf.mono hx).isExactOn_ball
      exact ⟨p, fun _ => hp⟩
    · exact ⟨fun _ => 0, fun h => (hx h).elim⟩
  exact Classical.skolem.mp H

private theorem increments {f p q : ℂ → ℂ} {a b x y : ℂ} {r : ℝ}
    (hp : ∀ z ∈ ball a r, HasDerivAt p (f z) z)
    (hq : ∀ z ∈ ball b r, HasDerivAt q (f z) z)
    (hx : x ∈ ball a r ∩ ball b r) (hy : y ∈ ball a r ∩ ball b r) :
    p y - p x = q y - q x := by
  have ho : IsOpen (ball a r ∩ ball b r) := isOpen_ball.inter isOpen_ball
  have hd : ∀ z ∈ ball a r ∩ ball b r, HasDerivAt (p - q) 0 z := by
    intro z hz
    simpa using (hp z hz.1).sub (hq z hz.2)
  have H := ((convex_ball a r).inter (convex_ball b r)).is_const_of_fderivWithin_eq_zero
    (𝕜 := ℂ) (f := p - q)
    (fun z hz => (hd z hz).differentiableAt.differentiableWithinAt)
    (fun z hz => by rw [fderivWithin_of_isOpen ho hz, (hd z hz).hasFDerivAt.fderiv]; simp)
    hx hy
  simp only [Pi.sub_apply] at H
  linear_combination -H

/-- Two nearby arcs can be compared using a common local primitive. -/
private theorem arc_difference {γ η : ℝ → ℂ} {D : Set ℂ} {f : ℂ → ℂ}
    {P : ℂ → ℂ → ℂ} {r : ℝ}
    (hr : 0 < r) (hf : DifferentiableOn ℂ f D)
    (hp : ∀ x, ball x r ⊆ D → ∀ z ∈ ball x r, HasDerivAt (P x) (f z) z)
    (hγ : ContDiffOn ℝ 1 γ J) (hη : ContDiffOn ℝ 1 η J)
    (hb : ∀ t ∈ J, ball (γ t) r ⊆ D) (hn : ∀ t ∈ J, η t ∈ ball (γ t) r) :
    orientedArcIntegral η f - orientedArcIntegral γ f =
      (P (γ 1) (η 1) - P (γ 1) (γ 1)) - (P (γ 0) (η 0) - P (γ 0) (γ 0)) := by
  let F := fun t => P (γ t) (η t) - P (γ t) (γ t)
  have H : ∀ t ∈ J, F =ᶠ[𝓝[J] t] fun u => P (γ t) (η u) - P (γ t) (γ u) := by
    intro t ht
    filter_upwards [self_mem_nhdsWithin,
      (hγ.continuousOn t ht).preimage_mem_nhdsWithin (ball_mem_nhds _ hr),
      (hη.continuousOn t ht).preimage_mem_nhdsWithin (isOpen_ball.mem_nhds (hn t ht))]
      with u hu h1 h2
    exact increments (hp _ (hb u hu)) (hp _ (hb t ht))
      ⟨mem_ball_self hr, h1⟩ ⟨hn u hu, h2⟩
  have Hc : ContinuousOn F J := by
    intro t ht
    refine ContinuousWithinAt.congr_of_eventuallyEq ?_ (H t ht) rfl
    have hq := (hp _ (hb t ht) _ (hn t ht)).continuousAt
    have hp₀ := (hp _ (hb t ht) _ (mem_ball_self hr)).continuousAt
    exact (hq.comp_continuousWithinAt (hη.continuousOn t ht)).sub
      (hp₀.comp_continuousWithinAt (hγ.continuousOn t ht))
  have hi := integrable_arc (f := f) hη
    (hf.continuousOn.comp hη.continuousOn (fun t ht => hb t ht (hn t ht)))
  have hj := integrable_arc (f := f) hγ
    (hf.continuousOn.comp hγ.continuousOn (fun t ht => hb t ht (mem_ball_self hr)))
  unfold orientedArcIntegral
  rw [← intervalIntegral.integral_sub hi hj]
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one Hc _ (hi.sub hj)
  intro t ht
  have ht' := Ioo_subset_Icc_self ht
  have he := H t ht'
  rw [nhdsWithin_eq_nhds.mpr (Icc_mem_nhds ht.1 ht.2)] at he
  exact (((hp _ (hb t ht') _ (hn t ht')).comp t (differentiable_arc hη ht).hasDerivAt).sub
    ((hp _ (hb t ht') _ (mem_ball_self hr)).comp t (differentiable_arc hγ ht).hasDerivAt)
    ).congr_of_eventuallyEq he

private theorem deform (N : ℕ) (hN : 1 ≤ N) (D : Set ℂ) (f : ℂ → ℂ)
    (H : Fin N → ℝ × ℝ → ℂ) (a b : ℂ)
    (hD : IsOpen D) (hf : DifferentiableOn ℂ f D)
    (hc : ∀ i, ContinuousOn (H i) (J ×ˢ J))
    (hm : ∀ i, MapsTo (H i) (J ×ˢ J) D)
    (hd : ∀ i, ∀ s ∈ J, ContDiffOn ℝ 1 (fun t : ℝ => H i (s,t)) J)
    (hj : ∀ s ∈ J, ∀ i : Fin N, ∀ hi : i.val+1 < N, H i (s,1) = H ⟨i.val+1,hi⟩ (s,0))
    (he : ∀ s ∈ J, H ⟨0,hN⟩ (s,0) = a ∧ H ⟨N - 1,Nat.sub_lt hN one_pos⟩ (s,1) = b) :
    (∀ i, ∀ s ∈ J, IntervalIntegrable (fun t : ℝ =>
      f (H i (s,t))*deriv (fun u => H i (s,u)) t) volume 0 1) ∧
    finiteContourIntegral (fun i t => H i (0,t)) f =
      finiteContourIntegral (fun i t => H i (1,t)) f := by
  constructor
  · intro i s hs
    exact integrable_arc (f := f) (hd i s hs) (hf.continuousOn.comp (hd i s hs).continuousOn
      (fun _ ht => hm i ⟨hs,ht⟩))
  cases N with
  | zero => omega
  | succ n =>
    let K := ⋃ i, H i '' (J ×ˢ J)
    have hcomp : IsCompact (J ×ˢ J) := isCompact_Icc.prod isCompact_Icc
    have hK : IsCompact K := isCompact_iUnion (fun i => hcomp.image_of_continuousOn (hc i))
    have hsub : K ⊆ D := iUnion_subset fun i => (hm i).image_subset
    obtain ⟨r,hr,hr'⟩ := hK.exists_thickening_subset_open hD hsub
    obtain ⟨P,hp⟩ := disks hf r
    let V := fun s => finiteContourIntegral (fun i t => H i (s,t)) f
    refine isPreconnected_Icc.induction₂ (fun s u => V s = V u) ?_
      (fun _ _ _ _ _ _ h k => h.trans k) (fun _ _ _ _ h => h.symm)
      (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
    intro s hs
    have hnear : ∀ᶠ u in 𝓝[J] s, ∀ i, ∀ t ∈ J, H i (u,t) ∈ ball (H i (s,t)) r := by
      refine eventually_all.mpr fun i => ?_
      obtain ⟨δ,hδ,hδ'⟩ := Metric.uniformContinuousOn_iff.mp
        (hcomp.uniformContinuousOn_of_continuous (hc i)) r hr
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ hδ)]
        with u hu hus t ht
      exact hδ' (u,t) ⟨hu,ht⟩ (s,t) ⟨hs,ht⟩
        (by rw [Prod.dist_eq]; exact max_lt hus (by simpa using hδ))
    filter_upwards [self_mem_nhdsWithin,hnear] with u hu hn
    let B := fun x y => P x y - P x x
    let E := fun i t => B (H i (s,t)) (H i (u,t))
    have eqi (i : Fin (n + 1)) :
        orientedArcIntegral (fun t => H i (u,t)) f -
        orientedArcIntegral (fun t => H i (s,t)) f = E i 1 - E i 0 := by
      refine arc_difference hr hf hp (hd i s hs) (hd i u hu) ?_ (hn i)
      intro t ht
      have h : H i (s,t) ∈ K := mem_iUnion.mpr ⟨i, (s,t), ⟨hs,ht⟩, rfl⟩
      exact (ball_subset_thickening h r).trans hr'
    have hj' (i : Fin n) : E i.castSucc 1 = E i.succ 0 := by
      unfold E
      rw [hj s hs i.castSucc (by simp), hj u hu i.castSucc (by simp)]
      rfl
    have ha : E 0 0 = 0 := by
      change P (H ⟨0,by omega⟩ (s,0)) (H ⟨0,by omega⟩ (u,0)) -
        P (H ⟨0,by omega⟩ (s,0)) (H ⟨0,by omega⟩ (s,0)) = 0
      rw [(he s hs).1,(he u hu).1,sub_self]
    have hb : E (Fin.last n) 1 = 0 := by
      change P (H ⟨n+1-1,by omega⟩ (s,1)) (H ⟨n+1-1,by omega⟩ (u,1)) -
        P (H ⟨n+1-1,by omega⟩ (s,1)) (H ⟨n+1-1,by omega⟩ (s,1)) = 0
      rw [(he s hs).2,(he u hu).2,sub_self]
    apply Eq.symm
    unfold V finiteContourIntegral
    rw [← sub_eq_zero, ← Finset.sum_sub_distrib]
    simp_rw [eqi]
    rw [Finset.sum_sub_distrib, Fin.sum_univ_castSucc (fun i => E i 1),
      Fin.sum_univ_succ (fun i => E i 0), ha, hb, add_zero, zero_add]
    simp_rw [hj', sub_self]

private theorem circle_norm (r : ℝ) (hr : 0 < r) (t : ℝ) : ‖positiveCircle r t‖ = r := by
  rw [positiveCircle, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr,
    mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one]

private theorem circle_close (r : ℝ) : positiveCircle r 1 = positiveCircle r 0 := by
  simp only [positiveCircle, mul_one, mul_zero, Complex.ofReal_zero, Complex.exp_zero,
    Complex.ofReal_mul, Complex.ofReal_ofNat]
  rw [mul_comm Complex.I, Complex.exp_two_pi_mul_I, mul_one]

private theorem circle_value (c : ℂ) (hc : c ≠ 0) (r : ℝ) (hr : 0 < r) :
    orientedArcIntegral (fun t => c * positiveCircle r t) (fun z => z⁻¹) =
      2 * (Real.pi : ℂ) * Complex.I := by
  let γ := fun t => c * positiveCircle r t
  have hd (t : ℝ) : HasDerivAt γ (γ t * (2 * (Real.pi : ℂ) * Complex.I)) t := by
    have hd₀ : HasDerivAt (fun u : ℝ => (2 * Real.pi * u : ℝ)) (2 * Real.pi) t := by
      simpa using (hasDerivAt_id' t).const_mul (2 * Real.pi)
    have h := (((hd₀.ofReal_comp.const_mul Complex.I).cexp).const_mul (r : ℂ)).const_mul c
    convert h using 1 <;> unfold γ positiveCircle <;> push_cast <;> ring
  have hn (t : ℝ) : γ t ≠ 0 :=
    mul_ne_zero hc (norm_pos_iff.mp ((circle_norm r hr t).symm ▸ hr))
  change (∫ t in (0 : ℝ)..1, (γ t)⁻¹ * deriv γ t) = _
  simp_rw [fun t => (hd t).deriv, fun t => inv_mul_cancel_left₀ (hn t)]
  simp

private theorem winding (Z : ℂ → ℂ) (hZ : AnalyticAt ℂ Z 0) (hz : Z 0 = 0)
    (hc : deriv Z 0 ≠ 0) :
    ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ r : ℝ, 0 < r → r < r₀ →
      (∀ t ∈ J, Z (positiveCircle r t) ≠ 0) ∧
      integralWindingIndex (Z ∘ positiveCircle r) = 1 := by
  let c := deriv Z 0
  have hc' : 0 < ‖c‖ := norm_pos_iff.mpr hc
  have ht := hZ.differentiableAt.hasDerivAt.tendsto_slope_zero
  have hnear : ∀ᶠ z in 𝓝 (0 : ℂ), z ≠ 0 → ‖Z z - c * z‖ < ‖c‖ * ‖z‖ := by
    change ∀ᶠ z in 𝓝 (0 : ℂ), z ∈ ({0} : Set ℂ)ᶜ → ‖Z z - c * z‖ < ‖c‖ * ‖z‖
    rw [← eventually_nhdsWithin_iff]
    filter_upwards [ht.eventually (ball_mem_nhds c hc'), self_mem_nhdsWithin] with z h hne
    have hne' : z ≠ 0 := hne
    change dist (z⁻¹ • (Z (0 + z) - Z 0)) c < ‖c‖ at h
    rw [dist_eq_norm, zero_add, hz, sub_zero, smul_eq_mul] at h
    have he : (z⁻¹ * Z z - c) * z = Z z - c * z := by
      rw [sub_mul, mul_comm z⁻¹, mul_assoc, inv_mul_cancel₀ hne', mul_one]
    rw [← he, norm_mul]
    exact mul_lt_mul_of_pos_right h (norm_pos_iff.mpr hne')
  obtain ⟨r₀,hr₀,h₀⟩ := Metric.eventually_nhds_iff.mp (hnear.and hZ.eventually_analyticAt)
  refine ⟨r₀, hr₀, ?_⟩
  intro r hr hrr
  let γ := fun t => c * positiveCircle r t
  let η := Z ∘ positiveCircle r
  have mem (t : ℝ) : dist (positiveCircle r t) 0 < r₀ := by
    rwa [dist_zero_right, circle_norm r hr]
  have close (t : ℝ) : η t ∈ ball (γ t) (‖c‖ * r) := by
    have hp : positiveCircle r t ≠ 0 := norm_pos_iff.mp (by rwa [circle_norm r hr])
    have hn := (h₀ (mem t)).1 hp
    rw [circle_norm r hr] at hn
    exact mem_ball.mpr (by rw [dist_eq_norm]; exact hn)
  have inside (t : ℝ) : ball (γ t) (‖c‖ * r) ⊆ ({0} : Set ℂ)ᶜ := by
    intro z h
    change z ≠ 0
    rintro rfl
    rw [mem_ball,dist_zero_left] at h
    simp only [γ,norm_mul,circle_norm r hr] at h
    exact lt_irrefl _ h
  refine ⟨fun t _ => inside t (close t), ?_⟩
  have hf : DifferentiableOn ℂ (fun z : ℂ => z⁻¹) ({0} : Set ℂ)ᶜ :=
    differentiableOn_id.inv (fun _ h => h)
  obtain ⟨P,hp⟩ := disks hf (‖c‖ * r)
  have hcircle : ContDiff ℝ 1 (positiveCircle r) := by
    change ContDiff ℝ 1 (fun t => (r : ℂ) * Complex.exp
      (Complex.I * Complex.ofRealCLM (2 * Real.pi * t)))
    fun_prop
  have hγ : ContDiffOn ℝ 1 γ J := (contDiff_const.mul hcircle).contDiffOn
  have hη : ContDiffOn ℝ 1 η J := by
    intro t _
    have ha := (h₀ (mem t)).2
    have h₁ : ContDiffAt ℝ 1 Z (positiveCircle r t) :=
      (ha.contDiffAt (n := 1)).restrict_scalars ℝ
    exact (h₁.comp t hcircle.contDiffAt).contDiffWithinAt
  have hd := arc_difference (mul_pos hc' hr) hf hp hγ hη (fun t _ => inside t)
    (fun t _ => close t)
  have hγ' : γ 1 = γ 0 := congrArg (c * ·) (circle_close r)
  have hη' : η 1 = η 0 := congrArg Z (circle_close r)
  rw [hγ', hη', sub_self, sub_eq_zero] at hd
  unfold integralWindingIndex
  rw [hd, circle_value c hc r hr, div_self]
  exact mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero))
    Complex.I_ne_zero

end ArcProof

/-- All integrability, orientation, local image winding and finite homotopy
conditions are stated explicitly. No assumed coefficient/residue transfer is a field. -/
theorem contour_substitution_complete :
    (∀ (γ : ℝ → ℂ) (Z f : ℂ → ℂ) (U : Set ℂ), IsOpen U →
      ContDiffOn ℝ 1 γ (Icc (0:ℝ) 1) →
      Set.MapsTo γ (Icc (0:ℝ) 1) U → AnalyticOnNhd ℂ Z U →
      ContinuousOn f (Z '' (γ '' Icc (0:ℝ) 1)) →
      IntervalIntegrable (fun t : ℝ => f (Z (γ t))*deriv (Z ∘ γ) t) volume 0 1 ∧
      IntervalIntegrable (fun t : ℝ => f (Z (γ t))*deriv Z (γ t)*deriv γ t) volume 0 1 ∧
      orientedArcIntegral (Z ∘ γ) f =
        orientedArcIntegral γ (fun z => f (Z z)*deriv Z z)) ∧
    (∀ Z : ℂ → ℂ, AnalyticAt ℂ Z 0 → Z 0 = 0 → deriv Z 0 ≠ 0 →
      ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ r : ℝ, 0 < r → r < r₀ →
        (∀ t ∈ Icc (0:ℝ) 1, Z (positiveCircle r t) ≠ 0) ∧
        integralWindingIndex (Z ∘ positiveCircle r) = 1) ∧
    (∀ (N : ℕ) (hN : 1 ≤ N) (D : Set ℂ) (f : ℂ → ℂ)
        (H : Fin N → ℝ × ℝ → ℂ) (a b : ℂ),
      IsOpen D → DifferentiableOn ℂ f D →
      (∀ i, ContinuousOn (H i) (Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1)) →
      (∀ i, Set.MapsTo (H i) (Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1) D) →
      (∀ i, ∀ s ∈ Icc (0:ℝ) 1,
        ContDiffOn ℝ 1 (fun t : ℝ => H i (s,t)) (Icc (0:ℝ) 1)) →
      (∀ s ∈ Icc (0:ℝ) 1, ∀ i : Fin N, ∀ hi : i.val+1 < N,
        H i (s,1) = H ⟨i.val+1,hi⟩ (s,0)) →
      (∀ s ∈ Icc (0:ℝ) 1, H ⟨0,by omega⟩ (s,0) = a ∧
        H ⟨N-1,by omega⟩ (s,1) = b) →
      (∀ i, ∀ s ∈ Icc (0:ℝ) 1,
        IntervalIntegrable (fun t : ℝ => f (H i (s,t))*deriv (fun u => H i (s,u)) t)
          volume 0 1) ∧
      finiteContourIntegral (fun i t => H i (0,t)) f =
        finiteContourIntegral (fun i t => H i (1,t)) f) := by
  refine ⟨?_, ArcProof.winding, ArcProof.deform⟩
  intro γ Z f U hU hγ hm hZ hf
  exact ArcProof.substitute hU hγ hm hZ hf

end WP.V5.Task2.HigherOrder.Repr2
