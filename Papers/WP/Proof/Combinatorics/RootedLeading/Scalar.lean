import Papers.WP.Proof.Combinatorics.RootedLeading.Classes
import Papers.WP.Proof.Combinatorics.RootedNonleading.Subset
import Papers.WP.Proof.Combinatorics.RootedBounds.Scalar

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 0
noncomputable section
open scoped BigOperators Classical ENNReal
universe u v w z
namespace WP.V5.Stage1.RootedLeading
open Set MeasureTheory WP.External WP.Critical WP.V5.Stage1.RootedClasses
open WP.V5.Stage1.RootedNonleading
variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} (T : MulticurveTopology.{u,v,w,z} G H)
  {g n r q : ℕ} (S : CutSkeleton r q) (U : Finset (Fin q)) (h d : Fin q → ℕ)

/-- Literal actual original leading-class scalar length statistic. -/
abbrev leadingStatistic (F : (Fin r → ℝ) → ℝ≥0∞)
    (X : G.Moduli g n (fun _ => 0)) : ℝ≥0∞ :=
  subsetStatistic T S U h (leadingClassSet T S U h d) F X

/-- Exact pointwise original scalar statistic partition. All original
ordered multicurves remain in T.orbitSum; there is no decorated-fibre claim. -/
theorem actual_statistic_partition (F : (Fin r → ℝ) → ℝ≥0∞)
    (X : G.Moduli g n (fun _ => 0)) :
    WP.V5.Stage1.RootedBounds.rootedStatistic T S U h d F X=
      leadingStatistic T S U h d F X+
        subsetStatistic T S U h (nonleadingClassSet T S U h d) F X :=
  class_sum_partition T S U h d (fun o => T.orbitSum o.val F X)

/-- Exact SAME-G ordinary scalar MI on the COMPLETE actual leading root
class set. Coefficient one is DERIVED for each class from its original
parent-genus root/tree, and every original Jacobian factor is retained. -/
theorem actual_leading_scalar_integral (MI : MirzakhaniIntegration G H T)
    (hS : S.Connected) (hU : U.Nonempty)
    (hCover : ∀ e : Fin r, S.edgeVertex (e,0)∈U ∨ S.edgeVertex (e,1)∈U)
    (hg : 3 ≤ g) (F : (Fin r → ℝ) → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ X, leadingStatistic T S U h d F X ∂G.wpMeasure g n (fun _ => 0))=
      ∫⁻ x : Fin r → ℝ in {x | ∀ e, 0≤x e},
        F x*ENNReal.ofReal (∑ o∈leadingClassSet T S U h d (g:=g) (n:=n), (T.cut o.val).volumeProduct G x)*
          ∏ e, ENNReal.ofReal (x e) := by
  have hParent : Stable g n := by unfold Stable;omega
  have h11 : (g,n)≠(1,1) := by intro he;have hh:=congrArg Prod.fst he;norm_num at hh;omega
  have h20 : (g,n)≠(2,0) := by intro he;have hh:=congrArg Prod.fst he;norm_num at hh;omega
  unfold leadingStatistic subsetStatistic
  rw [lintegral_finsetSum _ (fun o _ => MI.orbitSum_measurable o.val F hF)]
  calc
    _ = ∑ o∈leadingClassSet T S U h d (g:=g) (n:=n),
        ∫⁻ x : Fin r → ℝ in {x | ∀ e, 0≤x e},
          F x*ENNReal.ofReal ((T.cut o.val).volumeProduct G x)*∏ e, ENNReal.ofReal (x e) := by
      apply Finset.sum_congr rfl
      intro o ho
      rw [MI.orbit_integral o.val hParent h11 h20 F hF,
        actual_leading_class_coefficient_one T S U h d hS hU hCover (by omega) o ho,one_mul]
    _ = ∫⁻ x : Fin r → ℝ in {x | ∀ e, 0≤x e},
        ∑ o∈leadingClassSet T S U h d (g:=g) (n:=n),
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

/-- Exact normalized SAME-G leading scalar expectation. Positive finite
cusped mass is produced from normal P/G and used literally. -/
theorem actual_leading_probability_integral (MI : MirzakhaniIntegration G H T)
    (hS : S.Connected) (hU : U.Nonempty)
    (hCover : ∀ e : Fin r, S.edgeVertex (e,0)∈U ∨ S.edgeVertex (e,1)∈U)
    (hg : 3 ≤ g) (hn : 1 ≤ n) (F : (Fin r → ℝ) → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ X, leadingStatistic T S U h d F X ∂wpProbability G g n)=
      ∫⁻ x : Fin r → ℝ in {x | ∀ e, 0≤x e},
        F x*ENNReal.ofReal ((∑ o∈leadingClassSet T S U h d (g:=g) (n:=n), (T.cut o.val).volumeProduct G x)/cuspVolume G g n)*
          ∏ e, ENNReal.ofReal (x e) := by
  have hParent : Stable g n := by unfold Stable;omega
  have hV := WP.V5.CoefficientsVolume.actual_cusp_volume_positive P G g n hParent hn
  have hm : G.wpMeasure g n (fun _ => 0) univ=ENNReal.ofReal (cuspVolume G g n) :=
    (ENNReal.ofReal_toReal (G.finite_volume g n _ hParent (by simp))).symm
  have hne : (ENNReal.ofReal (cuspVolume G g n))≠0 := (ENNReal.ofReal_pos.mpr hV).ne'
  calc
    _ = (G.wpMeasure g n (fun _ => 0) univ)⁻¹*
        (∫⁻ X, leadingStatistic T S U h d F X ∂G.wpMeasure g n (fun _ => 0)) := by
      rw [wpProbability,lintegral_smul_measure]
      rfl
    _ = _ := by
      rw [actual_leading_scalar_integral T S U h d MI hS hU hCover hg F hF,hm,
        ←lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr hne)]
      apply lintegral_congr
      intro x
      rw [ENNReal.ofReal_div_of_pos hV,div_eq_mul_inv]
      ac_rfl

end WP.V5.Stage1.RootedLeading
