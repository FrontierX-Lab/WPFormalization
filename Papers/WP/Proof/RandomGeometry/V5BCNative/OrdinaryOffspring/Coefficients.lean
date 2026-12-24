import Papers.WP.Proof.RandomGeometry.V5BCNative.RawBlobDomain.All
import Papers.WP.Proof.RandomGeometry.V5BCNative.CutrootComparison.All

/-! Same actual native patch measure evaluated on ordinary black-cut-root
color/degree sectors. Published probability inputs belong to a separate module. -/
noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace WP.V5.Brownian.BC.OrdinaryOffspring
open WP.V5.Brownian.BC.Geometry Common VertexRoot CyclicReroot RedSlots CutRootComparison

def colorDegreeSet (ε K : ℕ) : Set RootBlobSeed :=
  {d | blackPorts d.1=K ∧ redBit d.1=ε ∧ ¬RootPortRed d.1}

theorem measurableSet_colorDegreeSet (ε K : ℕ) : MeasurableSet (colorDegreeSet ε K) :=
  by
    unfold colorDegreeSet
    exact measurableSet_shapeEvent (fun p => blackPorts p=K ∧ redBit p=ε ∧ ¬RootPortRed p)

open Classical in
theorem rootPatchMeasure_shapeEvent (P : PatchShape → Prop) :
    rootPatchMeasure {d | P d.1} = ∑' p : PatchShape,
      if P p then patchWeight p * patchAngularVolume p else 0 := by
  classical
  rw [rootPatchMeasure,Measure.sum_apply _ (measurableSet_shapeEvent P)]
  apply tsum_congr
  intro p
  rw [Measure.smul_apply,smul_eq_mul,
    Measure.map_apply (WP.V5.BC.measurable_sigma_inclusion p) (measurableSet_shapeEvent P)]
  by_cases hp : P p
  · have he : (Sigma.mk p) ⁻¹' {d : RootBlobSeed | P d.1} = univ := by ext x; simp [hp]
    rw [he]
    simp only [hp,↓reduceIte,patchAngularVolume]
  · have he : (Sigma.mk p) ⁻¹' {d : RootBlobSeed | P d.1} = ∅ := by ext x; simp [hp]
    rw [he,measure_empty,mul_zero]
    simp only [hp,↓reduceIte]

theorem rootPatchMeasure_colorDegreeSet (ε K : ℕ) :
    rootPatchMeasure (colorDegreeSet ε K) =
      ENNReal.ofReal (xiCrit^ε * ordinaryQ^((K:ℤ)-2)) * rawBlobCoefficient ε K := by
  classical
  rw [colorDegreeSet,rootPatchMeasure_shapeEvent (fun p => blackPorts p=K ∧ redBit p=ε ∧ ¬RootPortRed p),
    rawBlobCoefficient_eq_native,← ENNReal.tsum_mul_left]
  apply tsum_congr
  intro p
  by_cases hp : blackPorts p=K ∧ redBit p=ε ∧ ¬RootPortRed p
  · simp [hp,patchWeight,hp.1,hp.2.1]
  · simp only [hp,↓reduceIte,mul_zero]

/-- BC Def13's k-th offspring weight uses K=k+1 BLACK ports. -/
def rawOffspringWeight (k : ℕ) : ℝ≥0∞ :=
  (rawBlobCoefficient 0 (k+1)+ENNReal.ofReal xiCrit*rawBlobCoefficient 1 (k+1)) *
    ENNReal.ofReal (ordinaryQ^(((k+1:ℕ):ℤ)-2))

theorem cutRootDegreeMeasure_succ_atom (k : ℕ) :
    cutRootDegreeMeasure {k+1} = rawOffspringWeight k := by
  rw [cutRootDegreeMeasure_atom,cutRootDegreeSet_color_union,
    measure_union (noRed_blackRed_disjoint (k+1)) (measurableSet_blackRootRedSet (k+1))]
  have h0 : noRedDegreeSet (k+1)=colorDegreeSet 0 (k+1) := by
    ext d
    simp only [noRedDegreeSet,colorDegreeSet,mem_setOf_eq]
    constructor
    · rintro ⟨hK,hr⟩
      refine ⟨hK,hr,?_⟩
      intro hroot
      have h1 := rootPortRed_redBit_one d.1 hroot
      omega
    · rintro ⟨hK,hr,_⟩; exact ⟨hK,hr⟩
  have h1 : blackRootRedSet (k+1)=colorDegreeSet 1 (k+1) := rfl
  rw [h0,h1,rootPatchMeasure_colorDegreeSet,rootPatchMeasure_colorDegreeSet]
  unfold rawOffspringWeight
  have hξ : 0≤xiCrit := by rw [←legacy_xi]; exact WP.V5.BC.criticalXi_pos.le
  rw [pow_zero,one_mul,pow_one,ENNReal.ofReal_mul hξ]
  ring

end WP.V5.Brownian.BC.OrdinaryOffspring
