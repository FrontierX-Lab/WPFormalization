import Papers.WP.Proof.Combinatorics.RootedNonleading.Integral
import Papers.WP.Proof.Coefficients.V5CoefficientsVolume.PositiveVolumes
import Papers.WP.Proof.Combinatorics.AnchoredMI.Measurable
import Papers.WP.Proof.Critical.CutOrbitEnvelope

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 0
noncomputable section
open scoped BigOperators Classical ENNReal
universe u v w z
namespace WP.V5.Stage1.RootedNonleading
open Set MeasureTheory WP.External WP.Critical WP.V5.Stage1.RootedClasses
/-- Intrinsic source meaning of the complete nonleading class filter:
there is an ACTUAL realization with the selected genera, inherited cusp
histograms and original nonleading pattern. No convention on realization is
part of this equivalence in the unchanged source large-genus range. -/
theorem nonleadingClassSet_mem_iff_realization
    {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
    {H : HyperbolicCurveGeometry.{u,v,w} G} (T : MulticurveTopology.{u,v,w,z} G H)
    {g n r q : ℕ} (S : CutSkeleton r q) (hS : S.Connected)
    (U : Finset (Fin q)) (hU : U.Nonempty) (h d : Fin q → ℕ)
    (hlarge : 2*WP.V5.Stage1.RootedGenus.genusDeficit r q U h+(Finset.univ\U).card+16 ≤ g)
    (o : RootedOrbits T S U h (g:=g) (n:=n)) :
    o∈nonleadingClassSet T S U h d ↔
      ∃ R : S.Realization (T.cut o.val),
        (∀ i∈U, R.genus i=h i) ∧ (∀ i∈U, cutCuspHistogram R.cusps i=d i) ∧
        ¬WP.V5.Stage1.ProfileNonleading.OriginalLeading S U h R.genus := by
  constructor
  · intro ho
    obtain ⟨hr,hnon⟩ := Finset.mem_filter.mp ho
    exact ⟨selectedRealization T S U h o,selectedRealization_roots T S U h o,
      (Finset.mem_filter.mp hr).2,hnon⟩
  · rintro ⟨R,hr,hc,hnon⟩
    have he := selected_assignments_eq_of_realization T S hS U hU h hlarge o R hr
    apply Finset.mem_filter.mpr
    refine ⟨(rootedClassSet_mem_iff_realization T S U h hS hU hlarge d o).mpr ⟨R,hr,hc⟩,?_⟩
    rw [he.1]
    exact hnon

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} (T : MulticurveTopology.{u,v,w,z} G H)
  {g n r q : ℕ} (S : CutSkeleton r q) (U : Finset (Fin q)) (h : Fin q → ℕ)
  (J : Finset (RootedOrbits T S U h (g:=g) (n:=n)))

/-- Actual original scalar length-test sum over any finite subset of true
original rooted classes. This finite functional implication supplies no
class selection, count, law or asymptotic as a source assumption. -/
def subsetStatistic (F : (Fin r → ℝ) → ℝ≥0∞)
    (X : G.Moduli g n (fun _ => 0)) : ℝ≥0∞ :=
  ∑ o∈J, T.orbitSum o.val F X

lemma subsetStatistic_measurable (MI : MirzakhaniIntegration G H T)
    (F : (Fin r → ℝ) → ℝ≥0∞) (hF : Measurable F) :
    Measurable (subsetStatistic T S U h J F (g:=g) (n:=n)) :=
  Finset.measurable_sum _ (fun o _ => MI.orbitSum_measurable o.val F hF)

/-- Ordinary SAME-G scalar MI gives domination by the actual finite class
volume kernel. The corrected orientation-only coefficient is bounded by one,
not assumed equal to one on nonleading graphs. The original edges/Jacobian
remain literal; g>=3 excludes both classical exceptional parent types. -/
theorem actual_subset_scalar_integral_le (MI : MirzakhaniIntegration G H T)
    (hg : 3 ≤ g) (F : (Fin r → ℝ) → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ X, subsetStatistic T S U h J F X ∂G.wpMeasure g n (fun _ => 0)) ≤
      ∫⁻ x : Fin r → ℝ in {x | ∀ e, 0≤x e},
        F x*ENNReal.ofReal (∑ o∈J, (T.cut o.val).volumeProduct G x)*
          ∏ e, ENNReal.ofReal (x e) := by
  have hParent : Stable g n := by unfold Stable;omega
  have h11 : (g,n)≠(1,1) := by intro he;have hh:=congrArg Prod.fst he;norm_num at hh;omega
  have h20 : (g,n)≠(2,0) := by intro he;have hh:=congrArg Prod.fst he;norm_num at hh;omega
  unfold subsetStatistic
  rw [lintegral_finsetSum _ (fun o _ => MI.orbitSum_measurable o.val F hF)]
  calc
    _ ≤ ∑ o∈J,
        ∫⁻ x : Fin r → ℝ in {x | ∀ e, 0≤x e},
          F x*ENNReal.ofReal ((T.cut o.val).volumeProduct G x)*∏ e, ENNReal.ofReal (x e) := by
      apply Finset.sum_le_sum
      intro o _
      rw [MI.orbit_integral o.val hParent h11 h20 F hF]
      exact (mul_le_mul' (cut_orbit_coefficient_le_one T o.val) le_rfl).trans_eq (one_mul _)
    _ = ∫⁻ x : Fin r → ℝ in {x | ∀ e, 0≤x e},
        ∑ o∈J,
          F x*ENNReal.ofReal ((T.cut o.val).volumeProduct G x)*∏ e, ENNReal.ofReal (x e) :=
      (lintegral_finsetSum' _ (fun o _ => WP.V5.Stage1.AnchoredMI.actual_cut_integrand_aemeasurable P G
        (T.cut o.val) (T.cut_stable o.val) F hF)).symm
    _ = _ := by
      apply lintegral_congr
      intro x
      rw [←Finset.sum_mul,←Finset.mul_sum]
      congr 2
      exact (ENNReal.ofReal_sum_of_nonneg (fun o _ => by
        unfold MulticurveCutData.volumeProduct
        exact Finset.prod_nonneg (fun _ _ => ENNReal.toReal_nonneg))).symm

/-- Literal SAME-G normalized WP expectation is dominated by the actual
complete original rooted class-volume ratio integral. Positive finite mass
is produced from normal P/G, not an additional probability/result field. -/
theorem actual_subset_probability_integral_le (MI : MirzakhaniIntegration G H T)
    (hg : 3 ≤ g) (hn : 1 ≤ n) (F : (Fin r → ℝ) → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ X, subsetStatistic T S U h J F X ∂wpProbability G g n) ≤
      ∫⁻ x : Fin r → ℝ in {x | ∀ e, 0≤x e},
        F x*ENNReal.ofReal ((∑ o∈J, (T.cut o.val).volumeProduct G x)/cuspVolume G g n)*
          ∏ e, ENNReal.ofReal (x e) := by
  have hParent : Stable g n := by unfold Stable;omega
  have hV := WP.V5.CoefficientsVolume.actual_cusp_volume_positive P G g n hParent hn
  have hm : G.wpMeasure g n (fun _ => 0) univ=ENNReal.ofReal (cuspVolume G g n) :=
    (ENNReal.ofReal_toReal (G.finite_volume g n _ hParent (by simp))).symm
  have hne : (ENNReal.ofReal (cuspVolume G g n))≠0 := (ENNReal.ofReal_pos.mpr hV).ne'
  calc
    _ = (G.wpMeasure g n (fun _ => 0) univ)⁻¹*
        (∫⁻ X, subsetStatistic T S U h J F X ∂G.wpMeasure g n (fun _ => 0)) := by
      rw [wpProbability,lintegral_smul_measure]
      rfl
    _ ≤ (G.wpMeasure g n (fun _ => 0) univ)⁻¹*
        (∫⁻ x : Fin r → ℝ in {x | ∀ e, 0≤x e},
          F x*ENNReal.ofReal (∑ o∈J, (T.cut o.val).volumeProduct G x)*
            ∏ e, ENNReal.ofReal (x e)) :=
      mul_le_mul' le_rfl (actual_subset_scalar_integral_le T S U h J MI hg F hF)
    _ = _ := by
      rw [hm,←lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr hne)]
      apply lintegral_congr
      intro x
      rw [ENNReal.ofReal_div_of_pos hV,div_eq_mul_inv]
      ac_rfl


end WP.V5.Stage1.RootedNonleading
