import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.OriginalTwoCuspSpectrumSupport
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.OriginalUniformPrimitiveCount
import Papers.WP.Proof.Critical.PantsClusterDefinitions

/-! The full unoriented primitive spectrum of the literal two-cusp pants, including its waist. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function MeasureTheory
open scoped UpperHalfPlane MatrixGroups NNReal ENNReal CompactlySupported Topology
namespace WP.V5.Spectral.SchulzeExact

open WP.V5.Spectral.FunnelWaistBorel
open WP.Geometry.HyperbolicModel.PrimitiveAxisBridge WP.Geometry.ActualOrientedPrimitive

local instance pantsFree (s : ℝ≥0) : IsCancelSMul (sourceGroup s) ℍ :=
  literalNormalSourceFamily.free s

def originalPantsSpectrum (s : ℝ≥0) : Measure ℝ≥0 :=
  Measure.sum fun γ : Classes.Primitive (sourceGroup s) =>
    Measure.dirac (Real.toNNReal (Classes.length (sourceGroup s) γ))

instance originalPantsSpectrum_locallyFinite (s : ℝ≥0) :
    IsLocallyFiniteMeasure (originalPantsSpectrum s) := by
  constructor
  intro x
  refine ⟨Iic (x + 1), Iic_mem_nhds (by simp), ?_⟩
  obtain ⟨_, _, hu, _, _, hfin⟩ := uniform_original_primitive_count s
  have h := (hfin s hu ((x + 1 : ℝ≥0) : ℝ) (by positivity)).1
  have : Finite {γ : Classes.Primitive (sourceGroup s) //
      Real.toNNReal (Classes.length (sourceGroup s) γ) ∈ Iic (x + 1)} :=
    h.subset (fun _ hγ => Real.toNNReal_le_iff_le_coe.mp hγ) |>.to_subtype
  rw [originalPantsSpectrum, WP.RandomGeometry.sum_dirac_apply_eq_natCard _ _ measurableSet_Iic]
  exact ENNReal.natCast_lt_top _

abbrev PositivePantsClass :=
  {C : WordClass // Active 0 C ∨ ∃ b : Bool, C = pinchingClass b}

theorem original_positive_class_equiv (s : ℝ≥0) (hs : s ≠ 0) :
    ∃ e : Classes.Primitive (sourceGroup s) × Bool ≃ PositivePantsClass,
      ∀ x, classLength (s : ℝ) (e x).val = Classes.length (sourceGroup s) x.1 := by
  have hact (C : WordClass) :
      Active (s : ℝ) C ↔ Active 0 C ∨ ∃ b : Bool, C = pinchingClass b := by
    rw [marked_active_iff, and_iff_right hs]
  let e := (twoSheetEquiv (sourceGroup s)).trans
    ((primitiveClassEquiv s).trans (Equiv.subtypeEquivRight hact))
  refine ⟨e, fun p => ?_⟩
  let o := twoSheetEquiv (sourceGroup s) p
  have he : (e p).val = ((primitiveClassEquiv s) o).val := rfl
  rw [he]
  have hl := primitiveClassEquiv_length s ((primitiveClassEquiv s) o)
  rw [Equiv.symm_apply_apply] at hl
  rw [← hl]
  exact length_twoSheetEquiv _ p.1 p.2

theorem original_pants_spectrum_two_sheets (s : ℝ≥0) (hs : s ≠ 0) :
    (originalPantsSpectrum s + originalPantsSpectrum s) =
      Measure.sum (fun C : PositivePantsClass =>
        Measure.dirac (Real.toNNReal (classLength (s : ℝ) C.val))) := by
  classical
  obtain ⟨e, he⟩ := original_positive_class_equiv s hs
  rw [← Measure.sum_comp_equiv e]
  ext U hU
  rw [Measure.add_apply, originalPantsSpectrum, Measure.sum_apply _ hU, Measure.sum_apply _ hU,
    ENNReal.tsum_prod']
  simp only [Function.comp_apply, he, tsum_fintype, Fintype.sum_bool, ENNReal.tsum_add]

end WP.V5.Spectral.SchulzeExact
