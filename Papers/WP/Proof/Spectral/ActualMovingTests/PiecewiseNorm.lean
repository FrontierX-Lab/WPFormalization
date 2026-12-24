import Papers.WP.Proof.Spectral.ActualMovingTests.ScaledProduct
import Papers.WP.Proof.Spectral.Chebyshev.Definitions
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace WP.V5.Spectral.ScaledComposition
open Set Filter
open WP.V5.Task2.CriticalMoving
open scoped Topology

/-- The ordinary lower support condition gives a genuine open zero germ,
including at x=1, using only right continuity of J at 1. -/
lemma piecewise_quotient_zero_germ (J φ : ℝ → ℝ) (a c : ℝ)
    (hJ : ContinuousWithinAt J (Ici 1) 1) (hJone : J 1=0)
    (hJpos : MapsTo J (Ici 1) (Ici 0)) (ha : 0<a) (hc : 0<c)
    (hφ : ∀ t : ℝ, 0≤t → t<a → φ t=0) {x : ℝ} (hx : x≤1) :
    (fun y => if y≤1 then 0 else φ (J y/c^2)/y) =ᶠ[𝓝 x] (fun _ => 0) := by
  by_cases hx1 : x<1
  · filter_upwards [Iio_mem_nhds hx1] with y hy
    simp only [ite_eq_left (show y≤1 from le_of_lt hy)]
  · have heq : x=1 := le_antisymm hx (le_of_not_gt hx1)
    subst x
    have hcut : J 1<a*c^2 := by rw [hJone];positivity
    have hg : ∀ᶠ y in 𝓝[Ici 1] 1, J y<a*c^2 := hJ.eventually (Iio_mem_nhds hcut)
    filter_upwards [eventually_nhdsWithin_iff.mp hg] with y hy
    by_cases hlow : y≤1
    · simp only [ite_eq_left hlow]
    · have hy1 : 1≤y := (lt_of_not_ge hlow).le
      have ht : φ (J y/c^2)=0 := hφ _
        (div_nonneg (hJpos hy1) (sq_nonneg c))
        ((div_lt_iff₀ (sq_pos_of_pos hc)).mpr (hy hy1))
      simp only [ite_eq_right hlow,ht,zero_div]

/-- Generic interval version of the complete original all-R norm estimate.
The normal smooth inverse hypotheses are EXPLICIT generic data, not a claim
that the actual source inverse's endpoint bridge has already been established.
No derivative bound or desired estimate is a premise. -/
lemma piecewise_quotient_compactDerivativeNorm (J φ : ℝ → ℝ) (a₀ a : ℝ)
    (ha₀ : 1<a₀) (ha : 0<a)
    (hJ : ContDiffOn ℝ (⊤:ℕ∞) J (Ici 1)) (hJone : J 1=0)
    (hJpos : MapsTo J (Ici 1) (Ici 0))
    (hφ : ContDiffOn ℝ (⊤:ℕ∞) φ (Ici 0))
    (hgap : ∀ t : ℝ, 0≤t → t<a → φ t=0)
    (htail : HasCompactSupport φ ∨ ∃ T V : ℝ, ∀ t : ℝ, T≤t → φ t=V) (R : ℕ) :
    ∃ M : ℝ, 0<M ∧ ∀ c ∈ Ioc (0:ℝ) 1,
      compactDerivativeNorm a₀ R (fun x => if x≤1 then 0 else φ (J x/c^2)/x) ≤ M/c^(2*R) := by
  obtain ⟨M,hM,hbound⟩ := scaled_quotient_c_jets J φ a₀ hJ hJpos hφ htail R
  refine ⟨M,hM,?_⟩
  intro c hc
  unfold compactDerivativeNorm
  apply csSup_le
  · exact ⟨|iteratedDeriv 0 (fun x => if x≤1 then 0 else φ (J x/c^2)/x) 0|,
      0,Nat.zero_le R,0,⟨le_rfl,(by linarith : (0:ℝ)≤a₀)⟩,rfl⟩
  · rintro v ⟨n,hn,x,hx,rfl⟩
    by_cases hx1 : x≤1
    · have hg := piecewise_quotient_zero_germ J φ a c
        (hJ.continuousOn 1 (by simp)) hJone hJpos ha hc.1 hgap hx1
      rw [hg.iteratedDeriv_eq n,iteratedDeriv_fun_const_zero,abs_zero]
      exact div_nonneg hM.le (pow_nonneg hc.1.le _)
    · have hxpos : 1<x := lt_of_not_ge hx1
      have hmap : MapsTo (fun y => J y/c^2) (Ici 1) (Ici 0) :=
        fun y hy => div_nonneg (hJpos hy) (sq_nonneg c)
      have hsm : ContDiffOn ℝ (⊤:ℕ∞) (fun y => φ (J y/c^2)/y) (Ici 1) :=
        (hφ.comp (hJ.div_const (c^2)) hmap).div contDiffOn_id
          (fun y hy => ne_of_gt (lt_of_lt_of_le zero_lt_one hy))
      have hca := (hsm x hxpos.le).contDiffAt (Ici_mem_nhds hxpos)
      have hg : (fun y => if y≤1 then 0 else φ (J y/c^2)/y) =ᶠ[𝓝 x]
          (fun y => φ (J y/c^2)/y) := by
        filter_upwards [Ioi_mem_nhds hxpos] with y hy
        simp only [ite_eq_right (not_le.mpr (show 1<y from hy))]
      rw [hg.iteratedDeriv_eq n,← iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Ici 1)
        (hca.of_le (by simp : (n:WithTop ℕ∞)≤(↑(⊤:ℕ∞):WithTop ℕ∞))) hxpos.le]
      exact hbound c hc n hn x ⟨hxpos.le,hx.2⟩

#print axioms piecewise_quotient_zero_germ
#print axioms piecewise_quotient_compactDerivativeNorm
end WP.V5.Spectral.ScaledComposition
