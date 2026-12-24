import Papers.WP.Proof.Spectral.Huang.ActualS2CurrentJoin.ExactNormalized
import Papers.WP.Proof.Spectral.Huang.ActualPairS2.ExactPlanarProduct

/-! Exact product limit for the finite Huang allocation on the source perimeter box. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w
open Set Filter MeasureTheory
open scoped Classical BigOperators ENNReal Topology

namespace WP.V5.AHS2CurrentJoin
open WP WP.External WP.External.HyperbolicPacking WP.V5.Spectral WP.V5.Local
open WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.Stage1.NonsimpleFunctional WP.V5.OrbitalS2 WP.V5.OrbitalLeadingPair

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  (M : HuangBorderedModuliFamily.{u,v,w} G)
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H}
  {hc : CompleteAmbient A} {SB : SourceBundle A hc} (W₀ : ClassicalWPSource SB)
  (Slices : ClassicalBorderedSlices W₀) (N : NativeBorderedFamilySource Slices M)

include W₀ Slices N in
private theorem planar_contribution_limit_eq_product
    (q₀ q₁ : ℕ×ℕ) (gs ns : ℕ→ℕ) (hg : Tendsto gs atTop atTop) (lam : ℝ) (hlam : 0<lam)
    (hd : Tendsto (fun i=>(ns i:ℝ)/(gs i:ℝ)) atTop (𝓝 lam))
    (f : ℝ→ℝ) (T B : ℝ) (hf : HuangTest f T B) (hpos : ∀t,0≤f t) :
    planarLimitContribution M q₀ q₁ lam f T =
      typeContribution M q₀ lam f T * typeContribution M q₁ lam f T := by
  unfold planarLimitContribution typeContribution
  split_ifs with h₀ h₁
  · have h := planar_profile_limit_eq_printed_product M W₀ Slices N q₀.1 q₀.2 q₁.1 q₁.2
      h₀.1 h₁.1 h₀.2 h₁.2 gs ns hg lam hlam hd f T B hf hpos
    have hLim : 0 ≤ planarProfileLimit M q₀.1 q₀.2 q₁.1 q₁.2 h₀.1 h₁.1 lam f T := by
      have ht := planar_profile_mean_tendsto M W₀ Slices N q₀.1 q₀.2 q₁.1 q₁.2
        h₀.1 h₁.1 h₀.2 h₁.2 gs ns hg lam hlam hd f T B hf
      apply le_of_tendsto_of_tendsto tendsto_const_nhds ht
      exact Eventually.of_forall (fun i => by
        simpa only [genusMeanContribution,planarProfileMean,dite_eq_left h₀,dite_eq_left h₁] using
          genus_mean_nonnegative M q₀ q₁ 0 0 (gs i) (ns i) f T hpos)
    have he := congrArg ENNReal.toReal h
    simpa only [ENNReal.toReal_ofReal hLim,ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (actual_type_nonneg M q₀.1 q₀.2 h₀.1 lam hlam f T hpos),
      ENNReal.toReal_ofReal (actual_type_nonneg M q₁.1 q₁.2 h₁.1 lam hlam f T hpos)] using he
  all_goals simp only [mul_zero,zero_mul]

include W₀ Slices N in
/-- Summing the exact original planar products gives the whole nonsimple
orbital functional squared. All selected positive genera remain in the finite
sum and tend to zero. -/
theorem actual_finite_box_mean_tendsto_omega_sq
    (Q : Finset (ℕ×ℕ)) (K : ℕ) (hK : 0<K)
    (gs ns : ℕ→ℕ) (hg : Tendsto gs atTop atTop) (lam : ℝ) (hlam : 0<lam)
    (hd : Tendsto (fun i=>(ns i:ℝ)/(gs i:ℝ)) atTop (𝓝 lam))
    (f : ℝ→ℝ) (T B : ℝ) (hf : HuangTest f T B) (hpos : ∀t,0≤f t)
    (hQ : finiteTypeSet T ⊆ Q) :
    Tendsto (fun i=>∑q₀∈Q,∑q₁∈Q,∑z₀:Fin K,∑z₁:Fin K,
      genusMeanContribution M q₀ q₁ z₀.val z₁.val f T (gs i) (ns i)) atTop
      (𝓝 ((nonsimpleFunctional M lam f T)^2)) := by
  let zero : Fin K := ⟨0,hK⟩
  have hz (v : Fin K) : v.val=0↔v=zero := by
    constructor
    · intro h
      apply Fin.ext
      exact h
    · intro h; rw [h]
  have hcollapse (a : ℝ) :
      (∑z₀:Fin K,∑z₁:Fin K,if z₀.val=0 ∧ z₁.val=0 then a else 0)=a := by
    simp_rw [hz,ite_and]
    simp
  have ht := tendsto_finsetSum Q (fun q₀ _ => tendsto_finsetSum Q (fun q₁ _ =>
    tendsto_finsetSum Finset.univ (fun z₀ _ => tendsto_finsetSum Finset.univ (fun z₁ _ =>
      genus_contribution_mean_tendsto M W₀ Slices N q₀ q₁ (z₀ : Fin K).val (z₁ : Fin K).val
        gs ns hg lam hlam hd f T B hf))))
  simp_rw [hcollapse,planar_contribution_limit_eq_product M W₀ Slices N
    _ _ gs ns hg lam hlam hd f T B hf hpos] at ht
  have hQsum : (∑q∈Q,typeContribution M q lam f T)=nonsimpleFunctional M lam f T := by
    rw [nonsimpleFunctional_eq_finite M (Classical.intrinsic_fibre_source W₀ Slices M N) f T B hf lam]
    symm
    exact Finset.sum_subset hQ (fun q _ hOutside =>
      typeContribution_zero_off_finite M (Classical.intrinsic_fibre_source W₀ Slices M N)
        f T B hf q hOutside lam)
  rwa [←Finset.sum_mul_sum,←pow_two,hQsum] at ht

end WP.V5.AHS2CurrentJoin
