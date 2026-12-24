import Papers.WP.Proof.Combinatorics.RootedBounds.Integral
import Papers.WP.Proof.Combinatorics.AnchoredMI.Measurable
import Papers.WP.Proof.Critical.CutOrbitEnvelope

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 0
noncomputable section
open scoped BigOperators Classical ENNReal
universe u v w z
namespace WP.V5.Stage1.RootedBounds
open Set MeasureTheory WP.External WP.Critical WP.V5.Stage1.RootedClasses
variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} (T : MulticurveTopology.{u,v,w,z} G H)
  {g n r q : ℕ} (S : CutSkeleton r q) (U : Finset (Fin q)) (h d : Fin q → ℕ)

/-- TRUE original ordered multicurve scalar length-test sum over the full
selected class set. Its intrinsic rooted-histogram interpretation is proved
under the unchanged SOURCE threshold by the frozen complete dictionary.
Outside that range no choice-independent histogram interpretation is asserted.
It is not a carrier fibre or an arbitrary law. -/
def rootedStatistic (F : (Fin r → ℝ) → ℝ≥0∞)
    (X : G.Moduli g n (fun _ => 0)) : ℝ≥0∞ :=
  ∑ o∈rootedClassSet T S U h d (g:=g) (n:=n), T.orbitSum o.val F X

lemma rootedStatistic_measurable (MI : MirzakhaniIntegration G H T)
    (F : (Fin r → ℝ) → ℝ≥0∞) (hF : Measurable F) :
    Measurable (rootedStatistic T S U h d F (g:=g) (n:=n)) :=
  Finset.measurable_sum _ (fun o _ => MI.orbitSum_measurable o.val F hF)

/-- Ordinary SAME-G scalar MI gives domination by the COMPLETE actual class
volume kernel. The corrected orientation-only coefficient is bounded by one,
not assumed equal to one on nonleading graphs. The original edges/Jacobian
remain literal; g>=3 excludes both classical exceptional parent types. -/
theorem actual_rooted_scalar_integral_le (MI : MirzakhaniIntegration G H T)
    (hg : 3 ≤ g) (F : (Fin r → ℝ) → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ X, rootedStatistic T S U h d F X ∂G.wpMeasure g n (fun _ => 0)) ≤
      ∫⁻ x : Fin r → ℝ in {x | ∀ e, 0≤x e},
        F x*ENNReal.ofReal (∑ o∈rootedClassSet T S U h d (g:=g) (n:=n), (T.cut o.val).volumeProduct G x)*
          ∏ e, ENNReal.ofReal (x e) := by
  have hParent : Stable g n := by unfold Stable;omega
  have h11 : (g,n)≠(1,1) := by intro he;have hh:=congrArg Prod.fst he;norm_num at hh;omega
  have h20 : (g,n)≠(2,0) := by intro he;have hh:=congrArg Prod.fst he;norm_num at hh;omega
  unfold rootedStatistic
  rw [lintegral_finsetSum _ (fun o _ => MI.orbitSum_measurable o.val F hF)]
  calc
    _ ≤ ∑ o∈rootedClassSet T S U h d (g:=g) (n:=n),
        ∫⁻ x : Fin r → ℝ in {x | ∀ e, 0≤x e},
          F x*ENNReal.ofReal ((T.cut o.val).volumeProduct G x)*∏ e, ENNReal.ofReal (x e) := by
      apply Finset.sum_le_sum
      intro o _
      rw [MI.orbit_integral o.val hParent h11 h20 F hF]
      exact (mul_le_mul' (cut_orbit_coefficient_le_one T o.val) le_rfl).trans_eq (one_mul _)
    _ = ∫⁻ x : Fin r → ℝ in {x | ∀ e, 0≤x e},
        ∑ o∈rootedClassSet T S U h d (g:=g) (n:=n),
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

end WP.V5.Stage1.RootedBounds
