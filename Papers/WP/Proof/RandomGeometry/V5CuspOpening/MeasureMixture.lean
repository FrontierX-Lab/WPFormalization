import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Sub

/-! Normalize the genuine degree-one contribution and remainder of the
original WP measure. The zero-remainder case still has a probability
remainder, without any arbitrary point selection. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
open Set MeasureTheory
open scoped ENNReal

namespace WP.V5.CuspOpening

/-- A raw WP cell decomposition gives the original probability mixture,
with the real volume ratio and with the original map in the first term. -/
theorem normalize_opening_cell_decomposition {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν β : Measure Y) (F : X → Y) (hF : Measurable F)
    (hμ₀ : μ univ ≠ 0) (hμfin : μ univ ≠ ∞) (hνfin : ν univ ≠ ∞)
    (hSplit : ν = Measure.map F μ + β) :
    let p := (μ univ).toReal/(ν univ).toReal
    ∃ R : Measure Y, IsProbabilityMeasure R ∧
      (ν univ)⁻¹ • ν =
        ENNReal.ofReal p • Measure.map F ((μ univ)⁻¹ • μ) +
          ENNReal.ofReal (1-p) • R := by
  let m := μ univ
  let n := ν univ
  let b := β univ
  have hMass : n = m+b := by
    simp only [n,hSplit,Measure.add_apply,Measure.map_apply hF MeasurableSet.univ,preimage_univ,m,b]
  have hβfin : b ≠ ∞ := ne_top_of_le_ne_top (show n ≠ ∞ from hνfin)
    (by rw [hMass]; exact le_add_left le_rfl)
  have hν₀ : n ≠ 0 := ne_of_gt ((zero_lt_iff.mpr hμ₀).trans_le (by rw [hMass]; exact le_add_right le_rfl))
  have hνR : 0 < n.toReal := ENNReal.toReal_pos hν₀ hνfin
  have hMassR : n.toReal = m.toReal+b.toReal := by rw [hMass,ENNReal.toReal_add hμfin hβfin]
  let p := m.toReal/n.toReal
  let Z := Measure.map F (m⁻¹ • μ)
  have hZ : IsProbabilityMeasure Z := by
    constructor
    rw [Measure.map_apply hF MeasurableSet.univ,preimage_univ,Measure.smul_apply,smul_eq_mul]
    exact ENNReal.inv_mul_cancel hμ₀ hμfin
  have hp : ENNReal.ofReal p = m*n⁻¹ := by
    dsimp only [p]
    rw [ENNReal.ofReal_div_of_pos hνR,ENNReal.ofReal_toReal hμfin,ENNReal.ofReal_toReal hνfin,div_eq_mul_inv]
  have hb : ENNReal.ofReal (1-p) = b*n⁻¹ := by
    have hr : 1-p = b.toReal/n.toReal := by
      dsimp only [p]
      apply (eq_div_iff hνR.ne').mpr
      rw [sub_mul,one_mul,div_mul_cancel₀ _ hνR.ne',hMassR]
      ring
    rw [hr,ENNReal.ofReal_div_of_pos hνR,ENNReal.ofReal_toReal hβfin,ENNReal.ofReal_toReal hνfin,
      div_eq_mul_inv]
  have hFirst : ENNReal.ofReal p • Z = n⁻¹ • Measure.map F μ := by
    change ENNReal.ofReal p • Measure.map F (m⁻¹ • μ) = _
    rw [hp,Measure.map_smul _ hF.aemeasurable,smul_smul]
    congr 1
    calc
      _ = n⁻¹*(m*m⁻¹) := by ac_rfl
      _ = _ := by rw [ENNReal.mul_inv_cancel hμ₀ hμfin,mul_one]
  change ∃ R : Measure Y, IsProbabilityMeasure R ∧
    n⁻¹ • ν = ENNReal.ofReal p • Z + ENNReal.ofReal (1-p) • R
  by_cases hb₀ : b = 0
  · refine ⟨Z,hZ,?_⟩
    have hβ : β = 0 := Measure.measure_univ_eq_zero.mp hb₀
    rw [hFirst,hb,hb₀,zero_mul,zero_smul,add_zero,hSplit,hβ,add_zero]
  · let R := b⁻¹ • β
    have hR : IsProbabilityMeasure R := by
      constructor
      change (b⁻¹ • β) univ = 1
      rw [Measure.smul_apply,smul_eq_mul]
      exact ENNReal.inv_mul_cancel hb₀ hβfin
    refine ⟨R,hR,?_⟩
    change n⁻¹ • ν = ENNReal.ofReal p • Z + ENNReal.ofReal (1-p) • (b⁻¹ • β)
    rw [hFirst,hb,smul_smul,hSplit,smul_add]
    congr 1
    congr 1
    symm
    calc
      _ = n⁻¹*(b*b⁻¹) := by ac_rfl
      _ = _ := by rw [ENNReal.mul_inv_cancel hb₀ hβfin,mul_one]

/-- The complete probability mixture already follows from the exact
unnormalized degree-one submeasure. Its complementary probability law
is recovered by subtraction from the same finite bordered measure. -/
theorem normalize_opening_submeasure {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) (F : X → Y) (hF : Measurable F)
    (hμ₀ : μ univ ≠ 0) (hμfin : μ univ ≠ ∞) (hνfin : ν univ ≠ ∞)
    (hDom : Measure.map F μ ≤ ν) :
    let p := (μ univ).toReal/(ν univ).toReal
    ∃ R : Measure Y, IsProbabilityMeasure R ∧
      (ν univ)⁻¹ • ν = ENNReal.ofReal p • Measure.map F ((μ univ)⁻¹ • μ) +
        ENNReal.ofReal (1-p) • R := by
  let _ : IsFiniteMeasure (Measure.map F μ) := ⟨by
    rw [Measure.map_apply hF MeasurableSet.univ,preimage_univ]
    exact lt_top_iff_ne_top.mpr hμfin⟩
  apply normalize_opening_cell_decomposition μ ν (ν - Measure.map F μ) F hF hμ₀ hμfin hνfin
  rw [add_comm,Measure.sub_add_cancel_of_le hDom]

end WP.V5.CuspOpening
