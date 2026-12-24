import Papers.WP.Proof.Critical.DisjointPants.AllCuspRatios
import Papers.WP.Proof.Critical.SurvivingMixedWindow

noncomputable section
set_option maxHeartbeats 0
universe u v w z
namespace WP.V5.Critical.DisjointPants
open WP WP.External WP.RandomGeometry WP.Critical MeasureTheory Filter
open scoped ENNReal Topology

lemma boundaryLengths_eq (n r : ℕ) (hn : 2*r ≤ n) (x : Fin r → ℝ) :
    survivingBoundaryLengths r 0 n x =
      activeBoundaryLengths (show r ≤ n-r by omega) x := by
  classical
  funext i
  by_cases hi : i.val < r
  · let j : Fin r := ⟨i.val,hi⟩
    have hij : Fin.castLE (show r ≤ n-r by omega) j = i := Fin.ext rfl
    have ha : activeBoundaryLengths (show r ≤ n-r by omega) x i = x j := by
      exact (congrArg (activeBoundaryLengths (show r ≤ n-r by omega) x) hij.symm).trans
        (activeBoundaryLengths_apply _ x j)
    rw [ha]
    change (if h : i.val<r then survivingBoundaryCore r 0 x ⟨i.val,h⟩ else 0)=x j
    rw [dite_eq_left hi]
    change Fin.append x (Fin.append (fun i : Fin 0 => x (Fin.natAdd r i))
      (fun i : Fin 0 => x (Fin.natAdd r i))) j=x j
    rw [Fin.append_right_nil _ _ rfl]
    rfl
  · simp only [survivingBoundaryLengths,survivingZeroPad,Nat.add_zero,
      dite_eq_right hi,activeBoundaryLengths]
    apply Eq.symm
    apply Finset.sum_eq_zero
    intro j _
    have hji : Fin.castLE (show r ≤ n-r by omega) j ≠ i := by
      intro h
      have := congrArg Fin.val h
      exact hi (this ▸ j.isLt)
    exact ite_eq_right hji

lemma contribution_eq (P : PsiTheory) (g n r : ℕ) (hn : 2*r ≤ n)
    (I : Fin r → Set ℝ) :
    ((n.descFactorial (2*r):ℝ)/((2:ℝ)^r*volumeModel P g n))*
      pantsWindowVolumeIntegral P g (n-r) r (show r ≤ n-r by omega) I =
      survivingMixedCutContribution P g n r 0 I := by
  unfold survivingMixedCutContribution survivingMixedVolumeIntegral pantsWindowVolumeIntegral
  simp only [Nat.sub_zero,Nat.mul_zero,Nat.add_zero]
  congr 1
  apply integral_congr_ae
  filter_upwards [] with x
  rw [boundaryLengths_eq n r hn x]

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} (T : MulticurveTopology.{u,v,w,z} G H)
  (MI : MirzakhaniIntegration G H T)

include MI in
/-- Pure two-cusp pants, fixed physical windows, all ordered disjoint slots.
This is a factorial-density limit, not a Poisson-law premise or conclusion. -/
lemma ordered_disjoint_moments_tendsto (n : ℕ → ℕ) (c : ℝ) (hc : 0 < c)
    (hn : Tendsto (fun g : ℕ => (n g:ℝ)/Real.sqrt g) atTop (𝓝 c))
    (r : ℕ) (I : Fin r → Set ℝ) (hI : ∀i,MeasurableSet (I i))
    (L : ℝ) (hL : 0 ≤ L) (hIL : ∀i,I i⊆Set.Icc 0 L) :
    Tendsto (fun g => ∫⁻ X : G.Moduli g (n g) (fun _=>0),
      (windowCount T X L I : ℝ≥0∞) ∂wpProbability G g (n g)) atTop
      (𝓝 (ENNReal.ofReal (∏i,∫s in I i,c^2/(8*Real.pi^2)*Real.sinh (s/2)))) := by
  have ht := ENNReal.continuous_ofReal.continuousAt.tendsto.comp
    (surviving_mixed_cut_contribution_tendsto P n c hc hn r 0 I hI L hL hIL)
  simp only [Fin.prod_univ_zero,mul_one,Fin.castAdd_zero] at ht
  change Tendsto (fun g => ENNReal.ofReal (survivingMixedCutContribution P g (n g) r 0 I))
    atTop (𝓝 (ENNReal.ofReal (∏i,∫s in I i,criticalIntensityDensity c s))) at ht
  simp only [criticalIntensityDensity] at ht
  apply ht.congr'
  filter_upwards [(surviving_critical_cusps_tendsto n c hc hn).eventually_ge_atTop (2*r),
    eventually_ge_atTop (3:ℕ)] with g hng hg
  rw [windowCount_probability_lintegral T MI hg hng L I hI hIL,
    contribution_eq P g (n g) r hng I]

end WP.V5.Critical.DisjointPants
