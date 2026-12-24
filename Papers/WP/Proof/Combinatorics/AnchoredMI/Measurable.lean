import Papers.WP.Proof.Combinatorics.AnchoredMI.Coefficient
import Papers.WP.Proof.RandomGeometry.PantsMomentIntegration

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 0
noncomputable section
open scoped BigOperators Classical ENNReal
universe u v
namespace WP.V5.Stage1.AnchoredMI
open Set MeasureTheory WP.External
variable {n r : ℕ}

/-- Each ORIGINAL component boundary coordinate is either its original cusp
zero or an actual original edge coordinate, including both sides of loops. -/
@[fun_prop] lemma continuous_boundaryLengths (D : MulticurveCutData n r)
    (c : Fin D.components) (i : Fin (D.boundaryCount c)) :
    Continuous (fun x : Fin r → ℝ => D.boundaryLengths x c i) := by
  cases hq : (Fintype.equivFin (D.Boundary c)).symm i with
  | inl j => simpa only [MulticurveCutData.boundaryLengths,hq] using (continuous_const : Continuous (fun _ : Fin r → ℝ => (0 : ℝ)))
  | inr e => simpa only [MulticurveCutData.boundaryLengths,hq] using (continuous_apply e.val.1 : Continuous (fun x : Fin r → ℝ => x e.val.1))

/-- The existing numerical finite WP polynomial, evaluated at the SAME
original physical boundary coordinates. It is only a total polynomial
extension used for measurability; actual volume is never redefined. -/
def modelCutProduct (P : PsiTheory) (D : MulticurveCutData n r) (x : Fin r → ℝ) : ℝ :=
  ∏ c, boundaryVolumeModel P (D.genus c) (D.boundaryCount c) (D.boundaryLengths x c)

@[fun_prop] lemma modelCutProduct_continuous (P : PsiTheory) (D : MulticurveCutData n r) :
    Continuous (modelCutProduct P D) := by
  unfold modelCutProduct boundaryVolumeModel
  fun_prop

/-- On the physical nonnegative orthant, this is EXACTLY the actual SAME-G
component WP product, by its existing ordinary finite polynomial identity. -/
lemma volumeProduct_eq_model (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    (D : MulticurveCutData n r) (hs : ∀ c, Stable (D.genus c) (D.boundaryCount c))
    (x : Fin r → ℝ) (hx : ∀ e, 0≤x e) : D.volumeProduct G x=modelCutProduct P D x := by
  unfold MulticurveCutData.volumeProduct modelCutProduct
  apply Finset.prod_congr rfl
  intro c _
  exact WP.Geometry.wpVolume_eq_boundaryVolumeModel P G _ _ _ (hs c) (D.boundaryLengths_nonneg x hx c)

/-- The actual scalar length-test cut integrand is a.e. measurable on the
ORIGINAL orthant, PROVED from the actual finite volume polynomial. No joint
WP/FN or measurability/result field is added to the source. -/
lemma actual_cut_integrand_aemeasurable
    (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    (D : MulticurveCutData n r) (hs : ∀ c, Stable (D.genus c) (D.boundaryCount c))
    (F : (Fin r → ℝ) → ℝ≥0∞) (hF : Measurable F) :
    AEMeasurable (fun x : Fin r → ℝ => F x*ENNReal.ofReal (D.volumeProduct G x)*∏ e, ENNReal.ofReal (x e))
      (volume.restrict {x : Fin r → ℝ | ∀ e, 0≤x e}) := by
  have hp : Measurable (fun x : Fin r → ℝ => ENNReal.ofReal (modelCutProduct P D x)) := by fun_prop
  have hj : Measurable (fun x : Fin r → ℝ => ∏ e, ENNReal.ofReal (x e)) := by fun_prop
  refine ((hF.mul hp).mul hj).aemeasurable.congr ?_
  filter_upwards [ae_restrict_mem (WP.RandomGeometry.pants_orthant_measurable r)] with x hx
  rw [volumeProduct_eq_model P G D hs x hx]
  rfl

end WP.V5.Stage1.AnchoredMI
