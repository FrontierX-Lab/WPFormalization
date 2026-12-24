import Papers.WP.Proof.Tight.CuspSpecialization
import Papers.WP.Proof.Geometry.Bridge
import Papers.WP.Proof.External.BuddLionsTightIntegration

/-! With no free labels to fill, the classical transform gives the full
fixed-boundary WP volume on the protected tight locus. -/

noncomputable section

namespace WP.TightMoments
open Set MeasureTheory External
open scoped ENNReal
universe u v w z

private theorem initial_tightPolynomial_eq_normalized_boundary (P : PsiTheory)
    (g p : ℕ) (L : Fin p → ℝ) :
    boundaryVolumeModel P g p L = (2 * Real.pi ^ 2) ^ (dimension g p) *
      tightShiftedPolynomial P g p 0 L := by
  let c := 2 * Real.pi ^ 2
  have hc : c ≠ 0 := by dsimp [c]; positivity
  unfold boundaryVolumeModel tightShiftedPolynomial
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d hd
  have hd' : ∑ i, d i ≤ dimension g p := (mem_degreeTuples_iff g p d).mp hd
  have hDim : dimension g p = deficit g (List.ofFn d) + ∑ i, d i := by
    unfold deficit
    simp only [List.length_ofFn, List.sum_ofFn]
    omega
  simp only [mixedBracket, List.sum_ofFn]
  change (4 : ℝ) ^ (∑ i, d i) * c ^ (deficit g (List.ofFn d)) *
      shifted P g (List.ofFn d) 0 *
      (∏ i, L i ^ (2*d i) / (4 ^ (d i) * ((2*d i+1).factorial : ℝ))) =
    c ^ (dimension g p) * (shifted P g (List.ofFn d) 0 *
      (∏ i, L i ^ (2*d i) / (c ^ (d i) * ((2*d i+1).factorial : ℝ))))
  simp_rw [div_mul_eq_div_div, Finset.prod_div_distrib, ← Finset.prod_pow_eq_pow_sum]
  rw [hDim, pow_add]
  field_simp [hc]
  rw [Finset.prod_pow_eq_pow_sum]

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  (T : TightRegions G) (B : BuddZonneveldTransform G T)

include B in
/-- The original positive lengths are fixed among the protected labels.
The zero-free coefficient of the registered transform recovers their
literal WP volume. -/
theorem zero_free_tight_volume_eq_wpVolume (g p : ℕ) (hs : Stable g p)
    (L : Fin p → ℝ) (hL : ∀ i, 0 ≤ L i) :
    tightVolume T g p 0 L (fun _ => 0) =
      wpVolume G g (p+0) (Fin.append L (fun _ : Fin 0 => 0)) := by
  have hlen : Fin.append L (fun _ : Fin 0 => 0) = L := by
    funext i
    simpa using (Fin.append_left L (fun _ : Fin 0 => (0 : ℝ)) i)
  rw [hlen]
  change tightVolume T g p 0 L (fun _ => 0) = wpVolume G g p L
  have hcoef := geometric_tight_cusp_coefficient T B g p hs L hL 0
  have hi : (0 : ℝ) ∈ Ico 0 xCritical := ⟨le_rfl, Analysis.xCritical_pos_parameter⟩
  have h0 := momentTightG_ofReal P g p L 0 hi
  rw [Analysis.inverseY_zero_value] at h0
  push_cast at h0
  simp only [Nat.add_zero, Nat.factorial_zero, Nat.cast_one, mul_one, realCoeff, WP.coeff,
    iteratedDeriv_zero, div_one, h0, Complex.ofReal_re] at hcoef
  rw [Geometry.wpVolume_eq_boundaryVolumeModel P G g p L hs hL,
    initial_tightPolynomial_eq_normalized_boundary P g p L]
  exact ((div_eq_iff (pow_ne_zero _ (by positivity :
    2 * Real.pi ^ 2 ≠ 0))).mp hcoef).trans (mul_comm _ _)

include B in
/-- The zero-free-label tight integral is a full WP integral at each fixed
protected length vector, as equality of measures on the original moduli. -/
theorem zero_free_tight_restrict_eq_wpMeasure (g p : ℕ) (hs : Stable g p)
    (L : Fin p → ℝ) (hL : ∀ i, 0 ≤ L i) :
    (G.wpMeasure g (p+0) (Fin.append L (fun _ : Fin 0 => 0))).restrict
        (T.region g p 0 L (fun _ => 0)) =
      G.wpMeasure g (p+0) (Fin.append L (fun _ : Fin 0 => 0)) := by
  let b := Fin.append L (fun _ : Fin 0 => (0 : ℝ))
  let μ := G.wpMeasure g (p+0) b
  let S := T.region g p 0 L (fun _ => 0)
  have hb : ∀ i, 0 ≤ b i := by
    intro i
    refine Fin.addCases (fun j => ?_) (fun j => j.elim0) i
    simpa only [b, Fin.append_left] using hL j
  have hμ : μ univ ≠ ⊤ := G.finite_volume g (p+0) b hs hb
  have hS : μ S ≠ ⊤ := ne_top_of_le_ne_top hμ (measure_mono (subset_univ _))
  have hmassReal : (μ S).toReal = (μ univ).toReal :=
    zero_free_tight_volume_eq_wpVolume T B g p hs L hL
  have hmass : μ S = μ univ := by
    simpa only [ENNReal.ofReal_toReal hS, ENNReal.ofReal_toReal hμ] using
      congrArg ENNReal.ofReal hmassReal
  have hMS : MeasurableSet S := T.measurable_region g p 0 L (fun _ => 0)
  have hnull : μ Sᶜ = 0 := by
    rw [measure_compl hMS hS, hmass, tsub_self]
  apply Measure.restrict_eq_self_of_ae_mem
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp hnull] with x hx
  exact not_not.mp hx

include B in
private theorem no_free_volume_eq (g p k : ℕ) (hk : k = 0) (hs : Stable g p)
    (L : Fin p → ℝ) (hL : ∀ i, 0 ≤ L i) (K : Fin k → ℝ) :
    tightVolume T g p k L K = wpVolume G g p L := by
  subst k
  have hK : K = fun _ => 0 := Subsingleton.elim _ _
  rw [hK, zero_free_tight_volume_eq_wpVolume T B g p hs L hL]
  have hlen : Fin.append L (fun _ : Fin 0 => 0) = L := by
    funext i
    simpa using (Fin.append_left L (fun _ : Fin 0 => (0 : ℝ)) i)
  rw [hlen]
  rfl

include B in
/-- With no free labels, both ends of the cut use the full original WP
volumes with their old fixed boundaries retained in the protected vector. -/
theorem zero_free_tight_cut_kernel_eq {p r : ℕ} (D : MulticurveCutData p r)
    (hs : ∀ c, Stable (D.genus c) (D.boundaryCount c))
    (L : Fin p → ℝ) (hL : ∀ i, 0 ≤ L i) (x : Fin r → ℝ) (hx : ∀ i, 0 ≤ x i) :
    D.tightCutKernel T L (fun _ : Fin 0 => 0) x =
      ∏ c, wpVolume G (D.genus c) (D.boundaryCount c) (D.tightProtectedLengths L x c) := by
  classical
  let a : Fin 0 → Fin D.components := Fin.elim0
  unfold MulticurveCutData.tightCutKernel
  rw [Finset.sum_eq_single a]
  · apply Finset.prod_congr rfl
    intro c _
    have hA : D.assignedCount a c = 0 := by
      unfold MulticurveCutData.assignedCount
      exact Fintype.card_eq_zero
    refine no_free_volume_eq T B _ _ _ hA (hs c) _ ?_ _
    intro i
    unfold MulticurveCutData.tightProtectedLengths
    split
    · exact hL _
    · exact hx _
  · intro b _ hab
    exact (hab (Subsingleton.elim _ _)).elim
  · intro ha
    exact (ha (Finset.mem_univ a)).elim

variable {H : HyperbolicCurveGeometry.{u,v,w} G}
  {Q : TightGeodesicGeometry G T H} {A : TightMulticurveTopology.{u,v,w,z} G T H Q}

include B in
/-- The existing classical tight cutting law becomes a full, prescribed
positive-boundary WP law for its zero-free-label orbital catalogue. -/
theorem zero_free_orbit_integral_of_fixed_lengths
    (I : BuddLionsTightIntegration G T H Q A)
    {g p r : ℕ} (o : A.Orbit g p r) (hs : Stable g p)
    (L : Fin p → ℝ) (hL : ∀ i, 0 ≤ L i)
    (F : (Fin r → ℝ) → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ X : TightSurface G g p 0 L (fun _ => 0), A.orbitSum o F X
      ∂G.wpMeasure g (p+0) (Fin.append L (fun _ => 0))) =
      I.coefficient o * ∫⁻ x : Fin r → ℝ in {x | ∀ i, 0 ≤ x i},
        F x * ENNReal.ofReal (∏ c, wpVolume G ((A.cut o).genus c)
          ((A.cut o).boundaryCount c) ((A.cut o).tightProtectedLengths L x c)) *
        ∏ i, ENNReal.ofReal (x i) := by
  have h := I.orbit_integral (k := 0) o hs L (fun _ => 0) hL (fun _ => le_rfl) F hF
  rw [zero_free_tight_restrict_eq_wpMeasure T B g p hs L hL] at h
  rw [h]
  congr 1
  have hOrth : MeasurableSet {x : Fin r → ℝ | ∀ i, 0 ≤ x i} := by
    change MeasurableSet {x : Fin r → ℝ | ∀ i, x i ∈ Ici (0 : ℝ)}
    rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun i => measurableSet_Ici.preimage (measurable_pi_apply i)
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem hOrth] with x hx
  rw [zero_free_tight_cut_kernel_eq T B (A.cut o) (A.cut_stable o) L hL x hx]

end WP.TightMoments
