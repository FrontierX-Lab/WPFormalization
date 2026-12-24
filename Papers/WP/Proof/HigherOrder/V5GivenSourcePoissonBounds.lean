import Papers.WP.Proof.HigherOrder.V5GivenSourcePoissonCoordinates
import Papers.WP.Proof.HigherOrder.V5PoissonFamilyNormalizedExpansion

set_option maxHeartbeats 1800000
noncomputable section
namespace WP.HigherOrder.V5
open Set Filter WP.V5.Task2.HigherOrder.Remaining WP.V5.Task2.HigherOrder.Remaining2
open scoped Topology

/-- Complete Poisson data for the prescribed source, before the common cutoff
is chosen. The same error estimate works for every admissible finite J. -/
lemma given_source_poisson_bounds (P : PsiTheory) (p : ℕ) (Ω U : Set ℂ)
    (L : ℕ → ℂ → ℂ) (S Bc Yc : ℂ → ℂ) (Cfe Bfe : ℝ)
    (hfamily : MarkedGevreyOneFamily P p Ω L Cfe Bfe)
    (hsource : OrdinaryMarkedSourceGerms p Ω U S Bc Yc) :
    ∃ (x Q : ℂ → ℂ) (Z : ℂ × ℂ → ℂ) (R ρ Camp ν0 Cpo Bpo : ℝ),
      OrdinaryOriginPhaseData p S Bc x Q Z R ρ ∧
      Metric.closedBall (0:ℂ) ρ ⊆ U ∧
      (∀ z : ℂ, ‖z‖ ≤ ρ → Yc z = PositiveConvolution.planarInverse P z) ∧
      (∀ u ν : ℂ, ‖u‖ < R → ‖ν‖ < R → ‖Z (u,ν)‖ < ρ) ∧
      0 < Camp ∧ 0 < ν0 ∧ ν0 < R ∧ 0 < Cpo ∧ 0 < Bpo ∧
      (∀ j, AnalyticOnNhd ℂ (originPoissonAmplitude P p j Bc L Z) (Metric.ball 0 R ×ˢ Metric.ball 0 R)) ∧
      (∀ j v, v ∈ Metric.ball (0:ℂ) R ×ˢ Metric.ball (0:ℂ) R →
        ‖originPoissonAmplitude P p j Bc L Z v‖ ≤ Camp*Bfe^j*(j.factorial:ℝ)) ∧
      (∀ ν ∈ Icc (0:ℝ) ν0, x ν = (XR (densityY (2*ν)):ℂ)) ∧
      poissonLeadingAmplitude P p Bc L Z 0 = 1 ∧
      (∀ ν : ℂ, ‖ν‖ ≤ ν0 → 1/2 ≤ ‖poissonLeadingAmplitude P p Bc L Z ν‖) ∧
      (∀ j, AnalyticOnNhd ℂ (normalizedPoissonFamilyCoefficient
        (fun s => originPoissonAmplitude P p s Bc L Z) j) (Metric.ball 0 ν0)) ∧
      (∀ j ν, ‖ν‖ < ν0 → ‖normalizedPoissonFamilyCoefficient
        (fun s => originPoissonAmplitude P p s Bc L Z) j ν‖ ≤ Cpo*Bpo^j*(j.factorial:ℝ)) ∧
      (∀ j, normalizedPoissonFamilyCoefficient (fun s => originPoissonAmplitude P p s Bc L Z) j 0 =
        (markedCoefficient P p j 0:ℂ)) ∧
      (∀ (h : ℝ) (k K J : ℕ), 0 < h → (k:ℝ)/h ≤ ν0 → (K:ℝ) ≤ h/2 → K ≤ J →
        Bfe*((J:ℝ)+1)/h ≤ 1/2 →
        ‖poissonFamilyOperator (fun s => originPoissonAmplitude P p s Bc L Z) J h k/
            poissonLeadingAmplitude P p Bc L Z (((k:ℝ)/h:ℝ):ℂ)-
          ∑ j ∈ Finset.range (K+1), (h:ℂ)⁻¹^j*normalizedPoissonFamilyCoefficient
            (fun s => originPoissonAmplitude P p s Bc L Z) j (((k:ℝ)/h:ℝ):ℂ)‖ ≤
              Cpo*Bpo^(K+1)*((K+1).factorial:ℝ)/h^(K+1)) ∧
      (∀ j (h : ℂ) (k : ℕ), h ≠ 0 → ‖(k:ℂ)/h‖ < R →
        WP.coeff (fun z => Complex.exp (h*S z)*originMarkedAmplitude P p j Bc L z) k =
          Complex.exp (h*(S (x ((k:ℂ)/h))-(k:ℂ)/h+(k:ℂ)/h*Complex.log (Q ((k:ℂ)/h))))*
            WP.coeff (fun u => Complex.exp (h*u)*originPoissonAmplitude P p j Bc L Z (u,(k:ℂ)/h)) k) := by
  obtain ⟨x,Q,Z,R,ρ,Camp,hordinary,hCamp,hρU,hYeq,hZmap,_hAmp,_hAmpr,hfa,hfb,hmatch,_hlead,hfzero,hterms⟩ :=
    given_source_poisson_coordinates P p Ω U L S Bc Yc Cfe Bfe hfamily hsource
  have hR := hordinary.1
  have hBc0 := hordinary.2.2.2.2.2.2.2.2.2.2.2.1
  have hBfe := hfamily.2.2.2.1
  have hLr := hfamily.2.2.2.2.2.2.1
  let f : ℕ → ℂ × ℂ → ℂ := fun j => originPoissonAmplitude P p j Bc L Z
  have hsub : Metric.ball (0:ℂ × ℂ) R ⊆ Metric.ball (0:ℂ) R ×ˢ Metric.ball (0:ℂ) R := by
    intro v hv
    have hn : ‖v‖ < R := by simpa only [Metric.mem_ball,dist_zero_right] using hv
    have hm : max ‖v.1‖ ‖v.2‖ < R := by simpa only [Prod.norm_def] using hn
    exact ⟨by simpa only [Metric.mem_ball,dist_zero_right] using (max_lt_iff.mp hm).1,
      by simpa only [Metric.mem_ball,dist_zero_right] using (max_lt_iff.mp hm).2⟩
  have hf0 : f 0 (0,0) = 1 := hfzero
  obtain ⟨νe,Cpo,Bpo,hνe,hνeR,hCpo,hBpo,hunit,hcoef,herror⟩ :=
    normalizedPoissonFamilyOperator_uniform_gevrey_one_expansion f R Camp Bfe hR hCamp hBfe
      (fun s => (hfa s).mono hsub) (fun s v hv => hfb s v (hsub hv)) hf0
  obtain ⟨rm,hrm,hmatchball⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hmatch)
  let ν0 : ℝ := min (νe/2) (rm/2)
  have hν0 : 0 < ν0 := lt_min (half_pos hνe) (half_pos hrm)
  have hν0e : ν0 < νe := (min_le_left _ _).trans_lt (half_lt_self hνe)
  have hν0m : ν0 < rm := (min_le_right _ _).trans_lt (half_lt_self hrm)
  have hzero : ∀ j, normalizedPoissonFamilyCoefficient f j 0 = (markedCoefficient P p j 0:ℂ) := by
    intro j
    rw [normalizedPoissonFamilyCoefficient_at_zero f hf0]
    rcases hordinary with ⟨_,_,_,_,_,_,_,_,_,_,_,hBc0,_,_,_,_,haxis,hphase⟩
    have hZ0 : Z 0 = 0 := by simpa only [Prod.zero_eq_mk] using (haxis 0 (by simpa only [norm_zero] using hR)).2.2.2.1
    exact originPoissonAmplitude_at_origin P p j Bc L Z hBc0
      (by simpa only [Complex.ofReal_zero] using hLr j 0 ⟨le_rfl,y₀_pos.le⟩) hZ0
      (hphase 0 0 (by simpa only [norm_zero] using hR) (by simpa only [norm_zero] using hR)).1
  refine ⟨x,Q,Z,R,ρ,Camp,ν0,Cpo,Bpo,hordinary,hρU,hYeq,hZmap,hCamp,hν0,hν0e.trans hνeR,hCpo,hBpo,
    hfa,hfb,?_,hfzero,?_,?_,?_,hzero,?_,hterms⟩
  · intro ν hν
    exact hmatchball (by rw [Real.dist_eq,sub_zero,abs_of_nonneg hν.1];exact hν.2.trans_lt hν0m) hν.1
  · intro ν hν
    simpa only [poissonFamilyCoefficient_zero,poissonLeadingAmplitude,f] using hunit ν (hν.trans hν0e.le)
  · intro j
    exact (hcoef j).1.mono (Metric.ball_subset_ball hν0e.le)
  · intro j ν hν
    exact (hcoef j).2 ν (hν.trans hν0e)
  · intro h k K J hh hν hK hKJ hbudget
    simpa only [poissonFamilyCoefficient_zero,poissonLeadingAmplitude,f] using
      herror h k K J hh (hν.trans hν0e.le) hK hKJ hbudget

end WP.HigherOrder.V5
