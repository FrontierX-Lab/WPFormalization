import Papers.WP.Proof.Spectral.Huang.AmbientSource.CompactTruncation
import Papers.WP.Proof.Spectral.RegularizedHeatSource.SelbergSourceProposal
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.Prod

/-! The actual local Eisenstein L² vectors and the literal normalized
continuous integration in (5.28)–(5.30). -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w

namespace WP.V5.AmbientSpectral

open WP.External WP.External.HyperbolicPacking WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.Task2.CriticalMoving WP.Geometry.HyperbolicModel
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} (A : AmbientRealization H)
  {hc : CompleteAmbient A} (B : SourceBundle A hc) (W : ClassicalWPSource B)
  (g n : ℕ) (hs : WP.Stable g n) (X : G.Moduli g n (fun _ => 0))

local notation "CuspSource" => ClassicalWPTypeSource.sourceCusps (ClassicalWPSource.typeData W g n hs) X
local notation "SourceSurface" => BorderedGeometry.surface (AmbientRealization.model A g n X)
local notation "SourceArea" => QuotientSurface.area SourceSurface

abbrev SourceEisensteinSections : Type :=
  let C := (W.typeData g n hs).sourceCusps X
  Fin C.atlas.count → ℂ → ActualPDE.Surface C.lift.group → ℂ

variable (E : SourceEisensteinSections A B W g n hs X)

/-- The literal Eisenstein function of the original labelled cusp, evaluated
on the critical line and on the common physical surface. -/
def actualEisensteinOnSource (j : Fin n) (r : ℝ) (x : (A.model g n X).surface.Point) : ℂ := by
  let C := CuspSource
  let := C.discrete
  let e := WP.V5.Stage1.CoherentLift.sourceIsometry SourceSurface (hc g n X) C.lift
  exact E (C.labels j) ((1/2:ℂ)+(r:ℂ)*Complex.I) (e.symm x)

/-- A continuous critical-line Eisenstein section need not be globally L².
Its unmodified product with the exact physical cutoff belongs to L². -/
theorem actual_eisenstein_restricted_memLp (Y : ℝ) (hY : 1 ≤ Y)
    (j : Fin n) (r : ℝ)
    (hE : Continuous (actualEisensteinOnSource A B W g n hs X E j r)) :
    MemLp ((truncation A B W g n hs X Y).indicator
      (actualEisensteinOnSource A B W g n hs X E j r)) 2 SourceArea := by
  let K := truncation A B W g n hs X Y
  let f := actualEisensteinOnSource A B W g n hs X E j r
  have hK : IsCompact K := actual_truncation_compact A B W g n hs X Y hY
  have hMeas : MeasurableSet K := hK.isClosed.measurableSet
  let : IsFiniteMeasure SourceArea := ⟨lt_top_iff_ne_top.mpr (QuotientSurface.finite_area SourceSurface)⟩
  obtain ⟨b,hb⟩ := (hK.image hE).isBounded.exists_norm_le
  apply MemLp.of_bound (hE.aestronglyMeasurable.indicator hMeas) (max b 0)
  apply ae_of_all
  intro x
  change ‖K.indicator f x‖ ≤ max b 0
  by_cases hx : x ∈ K
  · rw [indicator_of_mem hx]
    exact (hb (f x) ⟨x,hx,rfl⟩).trans (le_max_left _ _)
  · rw [indicator_of_notMem hx,norm_zero]
    exact le_max_right _ _

/-- The original truncated Eisenstein vector in the physical Hilbert space. -/
def retainedEisensteinVector (Y : ℝ) (hY : 1 ≤ Y) (j : Fin n) (r : ℝ)
    (hE : Continuous (actualEisensteinOnSource A B W g n hs X E j r)) : Lp ℂ 2 SourceArea :=
  (actual_eisenstein_restricted_memLp A B W g n hs X E Y hY j r hE).toLp
    ((truncation A B W g n hs X Y).indicator (actualEisensteinOnSource A B W g n hs X E j r))

theorem retainedEisensteinVector_norm_sq (Y : ℝ) (hY : 1 ≤ Y) (j : Fin n) (r : ℝ)
    (hE : Continuous (actualEisensteinOnSource A B W g n hs X E j r)) :
    ‖retainedEisensteinVector A B W g n hs X E Y hY j r hE‖^2 =
      ∫ x in truncation A B W g n hs X Y,
        Complex.normSq (actualEisensteinOnSource A B W g n hs X E j r x) ∂SourceArea := by
  let K := truncation A B W g n hs X Y
  let f := actualEisensteinOnSource A B W g n hs X E j r
  let v := retainedEisensteinVector A B W g n hs X E Y hY j r hE
  have hK : MeasurableSet K := (actual_truncation_area A B W g n hs X Y hY).1
  have hv : (v : _ → ℂ) =ᵐ[SourceArea] K.indicator f :=
    (actual_eisenstein_restricted_memLp A B W g n hs X E Y hY j r hE).coeFn_toLp
  have hInner : inner ℂ v v = ((∫ x in K,Complex.normSq (f x) ∂SourceArea : ℝ):ℂ) := by
    rw [L2.inner_def]
    calc
      _ = ∫ x, ((K.indicator (fun y => Complex.normSq (f y)) x : ℝ):ℂ) ∂SourceArea := by
        apply integral_congr_ae
        filter_upwards [hv] with x hx
        rw [hx]
        by_cases h : x ∈ K
        · rw [indicator_of_mem h,indicator_of_mem h,RCLike.inner_apply,Complex.mul_conj]
        · rw [indicator_of_notMem h,indicator_of_notMem h]
          simp
      _ = _ := by rw [integral_complex_ofReal,integral_indicator hK]
  have hReal := congrArg Complex.re hInner
  rw [inner_self_eq_norm_sq_to_K] at hReal
  change (((‖v‖:ℝ):ℂ)^(2:ℕ)).re = ((∫ x in K,Complex.normSq (f x) ∂SourceArea : ℝ):ℂ).re at hReal
  rwa [← Complex.ofReal_pow,Complex.ofReal_re,Complex.ofReal_re] at hReal

/-- The factor used in the source spectral expansion is exactly (1/(4π))
on the cusp labels times the full real line, with no half-line conversion. -/
def normalizedEisensteinMeasure (n : ℕ) : Measure (Fin n × ℝ) :=
  ENNReal.ofReal (1/(4*Real.pi)) • ((Measure.count : Measure (Fin n)).prod volume)

theorem integral_normalized_eisenstein (n : ℕ) (f : Fin n × ℝ → ℝ)
    (hf : Integrable f ((Measure.count : Measure (Fin n)).prod volume)) :
    (∫ p, f p ∂normalizedEisensteinMeasure n) =
      (1/(4*Real.pi))*∑ j : Fin n, ∫ r : ℝ, f (j,r) := by
  rw [normalizedEisensteinMeasure,integral_smul_measure,ENNReal.toReal_ofReal (by positivity),
    integral_prod _ hf,integral_count,smul_eq_mul]

end WP.V5.AmbientSpectral
