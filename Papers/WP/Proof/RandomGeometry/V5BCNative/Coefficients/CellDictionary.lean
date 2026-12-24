import Papers.WP.Proof.RandomGeometry.V5BCNative.Coefficients.SizeAtom
import Papers.WP.Proof.RandomGeometry.V5BCNative.Coefficients.CellSeriesEquation

/-! Minimal actual old/native cell dictionary, independent of the old Common
admission owner. The finite coordinate proof follows the frozen legacy bridge;
only the already proved finite-volume and branch-disintegration inputs are used. -/
noncomputable section
set_option autoImplicit false
namespace WP.V5.Brownian.BC.CoefficientRoot
open MeasureTheory Set
open scoped ENNReal

lemma actual_admissible_dictionary (θ:ℝ) (s:Shape) (x:Coordinates s) :
    WP.V5.BC.Admissible θ s x ↔ Admissible θ s x := by
  induction s generalizing θ with
  | nil => rfl
  | node v l r hl hr =>
    cases v
    have hf:WP.V5.BC.firstAngles l r x=firstAngles l r x:=rfl
    have hL:WP.V5.BC.leftCoordinates l r x=leftCoordinates l r x:=by
      funext i
      apply congrArg x
      apply Fin.ext
      rfl
    have hR:WP.V5.BC.rightCoordinates l r x=rightCoordinates l r x:=by
      funext i
      apply congrArg x
      apply Fin.ext
      rfl
    simp only [WP.V5.BC.Admissible,Admissible]
    rw [hf,hL,hR,hl,hr]

lemma actual_cellMeasure_dictionary (θ:ℝ) (s:Shape) :
    WP.V5.BC.cellMeasure θ s=cellMeasure θ s := by
  unfold WP.V5.BC.cellMeasure cellMeasure
  congr 1
  ext x
  exact actual_admissible_dictionary θ s x

lemma actual_treeCoefficient_dictionary (N:ℕ) (θ:ℝ) :
    WP.V5.BC.treeCoefficient N θ=treeCoefficient N θ := by
  simp only [WP.V5.BC.treeCoefficient,treeCoefficient,actual_cellMeasure_dictionary]

lemma actual_treeCoefficient_finite (N:ℕ) (θ:ℝ) : treeCoefficient N θ≠∞ := by
  rw [←actual_treeCoefficient_dictionary]
  exact (WP.V5.BC.treeCoefficient_lt_top θ N).ne

lemma actual_admissible_incoming_mono (θ φ:ℝ) (hθ:0≤θ) (hθφ:θ≤φ)
    (s:Shape) (x:Coordinates s) (hφ:Admissible φ s x) : Admissible θ s x := by
  cases s with
  | nil => exact ⟨hθ,lt_of_le_of_lt hθφ hφ.2⟩
  | node u l r =>
    cases u
    exact ⟨hθ,lt_of_le_of_lt hθφ hφ.2.1,lt_of_le_of_lt hθφ hφ.2.2.1,hφ.2.2.2⟩

lemma actual_treeCoefficient_incoming_le (N:ℕ) (θ φ:ℝ) (hθ:0≤θ) (hθφ:θ≤φ) :
    treeCoefficient N φ≤treeCoefficient N θ := by
  classical
  unfold treeCoefficient
  apply ENNReal.tsum_le_tsum
  intro s
  by_cases hs:s.numLeaves=N
  · simp only [ite_eq_left hs,cellMeasure,Measure.restrict_apply_univ]
    exact measure_mono (fun x hx=>actual_admissible_incoming_mono θ φ hθ hθφ s x hx)
  · simp only [ite_eq_right hs]
    exact le_rfl

lemma actual_treeCoefficient_real_incoming_le (N:ℕ) (θ φ:ℝ) (hθ:0≤θ) (hθφ:θ≤φ) :
    (treeCoefficient N φ).toReal≤(treeCoefficient N θ).toReal :=
  ENNReal.toReal_mono (actual_treeCoefficient_finite N θ)
    (actual_treeCoefficient_incoming_le N θ φ hθ hθφ)

end WP.V5.Brownian.BC.CoefficientRoot
