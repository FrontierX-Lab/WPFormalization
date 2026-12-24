import Papers.WP.Proof.Geometry.ActualCollarInflation.Actual

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
namespace WP.V5.Spectral.CollarInflation
open Set MeasureTheory
open WP.Geometry.HyperbolicModel Axial Axial.Classification
open scoped BigOperators UpperHalfPlane MatrixGroups ENNReal

/-- Every frame and length is computed from the SAME actual deck matrix.
This is not an independently supplied numerical length or genus profile. -/
def actualHyperbolicAddedMeasure (Γ:Subgroup SL(2,ℝ)) (b:ℝ) (gamma:Γ)
    (hg:2 < |Matrix.trace (gamma:SL(2,ℝ)).val|) (R:ℝ):Measure (OrbitSurface Γ):=
  actualAddedMeasure Γ (conjugator gamma hg) b (translationLength (gamma:SL(2,ℝ))) R

def actualFiniteAddedMeasure {I:Type*} (s:Finset I) (Γ:Subgroup SL(2,ℝ))
    (b:ℝ) (gamma:I→Γ) (hg:∀i,2 < |Matrix.trace (gamma i:SL(2,ℝ)).val|)
    (R:I→ℝ):Measure (OrbitSurface Γ):=
  ∑i∈s,actualHyperbolicAddedMeasure Γ b (gamma i) (hg i) (R i)

/-- The actual finite physical collar family has ADDED area bounded by its
literal inverse-translation-length sum. Multiplicities in the given finite
family are retained; no packing, expected-area or spectral field is used. -/
theorem actual_finite_added_area {I:Type*} (s:Finset I) (Γ:Subgroup SL(2,ℝ))
    (b:ℝ) (hb:0<b) (gamma:I→Γ) (hg:∀i,2 < |Matrix.trace (gamma i:SL(2,ℝ)).val|)
    (R:I→ℝ):
    actualFiniteAddedMeasure s Γ b gamma hg R univ ≤
      ENNReal.ofReal ((100*b^2)*(∑i∈s,(translationLength (gamma i:SL(2,ℝ)))⁻¹)) := by
  classical
  unfold actualFiniteAddedMeasure
  simp only [Measure.finsetSum_apply]
  calc
    _ ≤ ∑i∈s,ENNReal.ofReal (100*b^2/translationLength (gamma i:SL(2,ℝ))):=by
      apply Finset.sum_le_sum
      intro i _
      exact actual_added_collar_area Γ (conjugator (gamma i) (hg i)) b _ (R i) hb
        (translationLength_pos _ (hg i))
    _ = _:=by
      rw [←ENNReal.ofReal_sum_of_nonneg (fun i _=>div_nonneg (by positivity) (translationLength_pos _ (hg i)).le)]
      congr 1
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [div_eq_mul_inv]

end WP.V5.Spectral.CollarInflation
