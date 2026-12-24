import Papers.WP.Proof.Spectral.Huang.AmbientSource.ActualResolventSpectralParseval

/-! The ordinary native spectral coefficient integral yields the physical
retained-column pairing on the same truncation and native area. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w d

namespace WP.V5.AmbientSpectral

open WP.External WP.External.HyperbolicPacking WP.V5.Local WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.Spectral WP.V5.Spectral.DetectorProof WP.V5.Spectral.HuangContinuous
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Wrappers
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.RegularizedHeat.SourceProposal WP.Geometry.HyperbolicModel
open Set Filter MeasureTheory Polynomial
open scoped UpperHalfPlane MatrixGroups CStarAlgebra ComplexConjugate

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} (A : AmbientRealization H)
  {hc : CompleteAmbient A} (B : SourceBundle A hc) (W : ClassicalWPSource B)
  (g n : ℕ) (hs : WP.Stable g n) (X : G.Moduli g n (fun _ => 0))

local notation "Surface" => BorderedGeometry.surface (AmbientRealization.model A g n X)
local notation "Area" => QuotientSurface.area Surface
local notation "Lift" => sourceLift W g n hs X
local notation "Γ" => SL2Lift.group (sourceLift W g n hs X)
local notation "Native" => ActualPDE.Surface Γ
local notation "NativeL2" => ActualPDE.L2Space Γ
local notation "NativeArea" => ActualPDE.surfaceArea Γ
local notation "Coord" => sourceIsometry Surface (hc g n X) Lift
local notation "U" => sourceNativeL2Equiv Surface (hc g n X) Lift
local notation "CuspSource" => ClassicalWPTypeSource.sourceCusps (ClassicalWPSource.typeData W g n hs) X

variable {δ : Type d}
  (modes : δ → SourceTraceEigenmode A B W g n hs X)
  (E : SourceEisensteinSections A B W g n hs X)
  (u : δ → ActualPDE.Surface (sourceLift W g n hs X).group → ℂ)
  (hE : ∀ j r, Continuous (actualEisensteinOnSource A B W g n hs X E j r))
  (Y : ℝ) (hY : 1 ≤ Y)

local notation "Index" => δ ⊕ (Fin n × ℝ)
local notation "K" => truncation A B W g n hs X Y
local notation "χ" => actualTruncationCutoff A B W g n hs X Y hY
local notation "Columns" => sourceTraceColumn A B W g n hs X modes E hE Y hY

/-- The uncut native mode in the original normalized coefficient integral. -/
def nativeBruinCoefficientMode : Index → Native → ℂ := Sum.elim u (fun r =>
  E ((CuspSource).labels r.1) ((1/2:ℂ)+(r.2:ℂ)*Complex.I))

local notation "Mode" => nativeBruinCoefficientMode A B W g n hs X E u

private theorem source_retained_column_ae (t : Index)
    (hu : ∀ j, u j =ᵐ[NativeArea] ((modes j).2.val : Native → ℂ)) :
    ((Columns t : Lp ℂ 2 Area) : (Surface).Point → ℂ) =ᵐ[Area]
      (K).indicator (fun x => Mode t ((Coord).symm x)) := by
  cases t with
  | inl j =>
    let f := sourceTraceEigenvector A B W g n hs X (modes j)
    have hF := sourceTraceEigenvector_ae_native A B W g n hs X (modes j) (u j) (hu j)
    have hCut := actualTruncationCutoff_coe A B W g n hs X Y hY f
    change (fun x => ((χ) f) x) =ᵐ[Area] (K).indicator (fun x => u j ((Coord).symm x))
    filter_upwards [hCut,hF] with x hχ hf
    change ((χ) f) x = (K).indicator f x at hχ
    rw [hχ]
    by_cases hx : x ∈ K
    · rw [indicator_of_mem hx,indicator_of_mem hx]
      exact hf
    · rw [indicator_of_notMem hx,indicator_of_notMem hx]
  | inr q =>
    exact (actual_eisenstein_restricted_memLp A B W g n hs X E Y hY q.1 q.2 (hE q.1 q.2)).coeFn_toLp

/-- The exact pairing used by Bruin (3.9), pulled to the native quotient
by the same physical measure-preserving map as the closed Laplacian. -/
theorem sourceTraceColumn_inner_eq_native_coefficient (t : Index)
    (hu : ∀ j, u j =ᵐ[NativeArea] ((modes j).2.val : Native → ℂ)) (v : Lp ℂ 2 Area) :
    inner ℂ (Columns t) v = ∫ y, ((U).symm ((χ) v)) y * conj (Mode t y) ∂NativeArea := by
  let e := (Coord).toHomeomorph.toMeasurableEquiv
  let hm : MeasurePreserving e NativeArea Area := sourceIsometry_area Surface (hc g n X) Lift
  let v₀ := (U).symm ((χ) v)
  have hCompose := Lp.coeFn_compMeasurePreserving v₀ (hm.symm e)
  change (((U) v₀ : Lp ℂ 2 Area) : (Surface).Point → ℂ) =ᵐ[Area]
    fun x => v₀ (e.symm x) at hCompose
  rw [show (U) v₀ = (χ) v from (U).apply_symm_apply _] at hCompose
  have hNative : (fun y => ((χ) v) (e y)) =ᵐ[NativeArea] (fun y => v₀ y) := by
    filter_upwards [hm.quasiMeasurePreserving.ae hCompose] with y hy
    simpa only [MeasurableEquiv.symm_apply_apply] using hy
  have hCut := actualTruncationCutoff_coe A B W g n hs X Y hY v
  have hColumn := source_retained_column_ae A B W g n hs X modes E u hE Y hY t hu
  calc
    _ = ∫ x, ((χ) v) x * conj (Mode t (e.symm x)) ∂Area := by
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [hColumn,hCut] with x hC hV
      change (Columns t) x = (K).indicator (fun x => Mode t (e.symm x)) x at hC
      change ((χ) v) x = (K).indicator v x at hV
      rw [RCLike.inner_apply,hC,hV]
      by_cases hx : x ∈ K
      · rw [indicator_of_mem hx,indicator_of_mem hx]
      · simp only [indicator_of_notMem hx,map_zero,mul_zero,zero_mul]
    _ = ∫ y, ((χ) v) (e y) * conj (Mode t y) ∂NativeArea := by
      rw [← hm.integral_comp e.measurableEmbedding]
      simp only [MeasurableEquiv.symm_apply_apply]
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [hNative] with y hy
      rw [hy]

variable [MeasurableSpace δ] (hn : 1 ≤ n)

local notation "SpectralMeasure" => normalizedFullSpectralMeasure (δ := δ) n
local notation "Energy" => sourceTraceEnergy A B W g n hs X modes
local notation "R" => actualHuangNativeShiftedInverse A B W g n hs X hn

/-- The coefficient rule (3.9) on the native compact-cut vector gives the
actual cut compatibility used by the continuous quadratic identity. -/
theorem nativeBruinResolventCoefficients_of_native_pairing
    (J : NativeL2 →ₗᵢ[ℂ] Lp ℂ 2 SpectralMeasure)
    (hu : ∀ j, u j =ᵐ[NativeArea] ((modes j).2.val : Native → ℂ))
    (hRcoeff : ∀ x : NativeL2, ((J ((R) x) : Lp ℂ 2 SpectralMeasure) : Index → ℂ) =ᵐ[SpectralMeasure]
      fun t => (((1+Energy t)⁻¹:ℝ):ℂ)*J x t)
    (hNative : ∀ v : Lp ℂ 2 Area,
      ((J ((U).symm ((χ) v)) : Lp ℂ 2 SpectralMeasure) : Index → ℂ) =ᵐ[SpectralMeasure]
        fun t => ∫ y, ((U).symm ((χ) v)) y * conj (Mode t y) ∂NativeArea) :
    NativeBruinResolventCoefficients A B W g n hs X hn modes E hE Y hY J := by
  refine ⟨hRcoeff,?_⟩
  intro v
  filter_upwards [hNative v] with t ht
  exact ht.trans (sourceTraceColumn_inner_eq_native_coefficient A B W g n hs X modes E u hE Y hY t hu v).symm

variable [MeasurableSingletonClass δ] [Countable δ]

include hE in
/-- The complete polynomial diagonal uses the original Bruin native
coefficient integral. All physical column identifications follow in Lean. -/
theorem actual_huang_full_diagonal_of_native_bruin_pairing
    (b : HuangBump) (p : Polynomial ℝ) (L : ℝ) (Q : ℕ)
    (hYQ : 1 ≤ truncationHeight L Q)
    (hIdent : EisensteinIdentification Γ (CuspSource).atlas E)
    (hU : ∀ j, Measurable (u j))
    (hu : ∀ j, u j =ᵐ[NativeArea] ((modes j).2.val : Native → ℂ))
    (hMode : ∀ j, (modes j).2.val ≠ 0)
    (hBruin : NativeBruinHeightExpansion A B W g n hs X modes E u b p)
    (hBase : NativeBruinHeightExpansion A B W g n hs X modes E u b 1)
    (J : NativeL2 →ₗᵢ[ℂ] Lp ℂ 2 SpectralMeasure)
    (hRcoeff : ∀ x : NativeL2, ((J ((R) x) : Lp ℂ 2 SpectralMeasure) : Index → ℂ) =ᵐ[SpectralMeasure]
      fun t => (((1+Energy t)⁻¹:ℝ):ℂ)*J x t)
    (hNative :
      let cut := actualTruncationCutoff A B W g n hs X (truncationHeight L Q) hYQ
      ∀ v : Lp ℂ 2 Area,
        ((J ((U).symm (cut v)) : Lp ℂ 2 SpectralMeasure) : Index → ℂ) =ᵐ[SpectralMeasure]
          fun t => ∫ y, ((U).symm (cut v)) y * conj (Mode t y) ∂NativeArea)
    {ι : Type*} (basis : HilbertBasis ι ℂ (Lp ℂ 2 Area)) :
    let cut := actualTruncationCutoff A B W g n hs X (truncationHeight L Q) hYQ
    let T := actualHuangPolynomial A B W g n hs X hn b p
    HasSum (fun j => inner ℂ (basis j) (cut (T (cut (basis j)))))
      ((actualTrace A B W g n hs X b Q p L : ℝ):ℂ) := by
  have hC := nativeBruinResolventCoefficients_of_native_pairing A B W g n hs X modes E u hE
    (truncationHeight L Q) hYQ hn J hu hRcoeff hNative
  exact actual_huang_full_diagonal_of_bruin_coefficients A B W g n hs X hn modes E hE b p
    L Q hYQ u hIdent hU hu hMode hBruin hBase J hC basis

end WP.V5.AmbientSpectral
