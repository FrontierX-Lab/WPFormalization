import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.LiteralPinchingPhysicalKernel
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib.Topology.Compactness.Lindelof

/-! The fixed measured transition Hilbert space has a countable
orthonormal basis on its actual finite physical measure. -/

noncomputable section
set_option autoImplicit false

open Set MeasureTheory InnerProductSpace
open scoped ENNReal

namespace WP.V5.Spectral.SchulzeExact

/-- A fixed physical band admits a countable Hilbert basis. -/
theorem exists_countable_physical_band_basis (A A₁ : ℝ) :
    ∃ I : Set (Lp ℂ 2 (literalPinchingBandArea A A₁)), I.Countable ∧
      Nonempty (HilbertBasis I ℂ (Lp ℂ 2 (literalPinchingBandArea A A₁))) := by
  let ν := literalPinchingBandArea A A₁
  let H := Lp ℂ 2 ν
  let : IsFiniteMeasure ν := by unfold ν literalPinchingBandArea; infer_instance
  let : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by norm_num⟩
  letI : SecondCountableTopology H := by unfold H; infer_instance
  obtain ⟨I,e,hE⟩ := exists_hilbertBasis (𝕜 := ℂ) (E := H)
  refine ⟨I,?_,⟨e⟩⟩
  apply (HereditarilyLindelofSpace.isLindelof I).countable_of_isDiscrete
  apply isDiscrete_iff_forall_mem_exists_isOpen.mpr
  intro x hx
  refine ⟨Metric.ball x 1,Metric.isOpen_ball,?_⟩
  ext y
  constructor
  · rintro ⟨hy,hI⟩
    change y = x
    by_contra hne
    let i : I := ⟨y,hI⟩
    let j : I := ⟨x,hx⟩
    have hIJ : i ≠ j := fun h => hne (congrArg Subtype.val h)
    have hInner := e.orthonormal.inner_eq_zero hIJ
    have hNorm := norm_sub_sq (𝕜 := ℂ) (e i) (e j)
    rw [e.orthonormal.norm_eq_one,e.orthonormal.norm_eq_one,hInner,map_zero] at hNorm
    have hY : e i = y := congrFun hE i
    have hX : e j = x := congrFun hE j
    rw [Metric.mem_ball,dist_eq_norm] at hy
    rw [hY,hX] at hNorm
    nlinarith only [hNorm,hy,norm_nonneg (y-x)]
  · rintro rfl
    exact ⟨Metric.mem_ball_self zero_lt_one,hx⟩

end WP.V5.Spectral.SchulzeExact
