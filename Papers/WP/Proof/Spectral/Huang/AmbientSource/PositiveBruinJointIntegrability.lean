import Papers.WP.Proof.Spectral.Huang.AmbientSource.PositiveBruinLocalMass
import Papers.WP.Proof.Spectral.Huang.AmbientSource.PositiveSpectralDomination
import Papers.WP.Proof.Spectral.Huang.AmbientSource.RetainedEisensteinMeasurable

/-! Absolute joint integrability of the original signed spectral polynomial
on the same compact cutoff, from the already required positive pretrace. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w d

namespace WP.V5.AmbientSpectral

open WP.External WP.External.HyperbolicPacking WP.V5.Local WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.Spectral WP.V5.Spectral.DetectorProof WP.V5.Spectral.HuangContinuous
open WP.V5.Spectral.ActualMeanCorrection WP.V5.Spectral.MultiplierProperties
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Wrappers
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.RegularizedHeat.SourceProposal
open WP.Geometry.HyperbolicModel
open Set Filter MeasureTheory Polynomial
open scoped UpperHalfPlane MatrixGroups

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} (A : AmbientRealization H)
  {hc : CompleteAmbient A} (B : SourceBundle A hc) (W : ClassicalWPSource B)
  (g n : ℕ) (hs : WP.Stable g n) (X : G.Moduli g n (fun _ => 0))

local notation "S" => BorderedGeometry.surface (AmbientRealization.model A g n X)
local notation "Area" => QuotientSurface.area S
local notation "Lift" => sourceLift W g n hs X
local notation "Γ" => SL2Lift.group (sourceLift W g n hs X)
local notation "Native" => ActualPDE.Surface Γ
local notation "NativeArea" => ActualPDE.surfaceArea Γ
local notation "Coord" => sourceIsometry S (hc g n X) Lift
local notation "CuspSource" => ClassicalWPTypeSource.sourceCusps (ClassicalWPSource.typeData W g n hs) X

variable {δ : Type d} [MeasurableSpace δ] [MeasurableSingletonClass δ] [Countable δ]
  (modes : δ → SourceTraceEigenmode A B W g n hs X)
  (E : SourceEisensteinSections A B W g n hs X)
  (u : δ → ActualPDE.Surface (sourceLift W g n hs X).group → ℂ) (b : HuangBump) (p : Polynomial ℝ) (Y : ℝ)

local notation "Index" => δ ⊕ (Fin n × ℝ)
local notation "SpectralMeasure" => normalizedFullSpectralMeasure (δ := δ) n
local notation "K" => truncation A B W g n hs X Y
local notation "Base" => sourceTracePolynomialWeight A B W g n hs X modes b 1
local notation "Weight" => sourceTracePolynomialWeight A B W g n hs X modes b p
local notation "Density" => sourceTraceDensity A B W g n hs X modes E Y
local notation "pDensity" => nativeBruinTraceDensity A B W g n hs X E u

/-- The original positive pretrace suffices for joint integrability of every
signed polynomial weight on the same physical truncation. -/
theorem sourceTraceJointIntegrable_of_positive_bruin
    (hIdent : EisensteinIdentification Γ (CuspSource).atlas E)
    (hE : ∀ j r, Continuous (actualEisensteinOnSource A B W g n hs X E j r))
    (hU : ∀ j, Measurable (u j))
    (hu : ∀ j, u j =ᵐ[NativeArea] ((modes j).2.val : Native → ℂ))
    (hModes : ∀ j, 0 ≤ (modes j).1) (hY : 1 ≤ Y)
    (hBruin : NativeBruinDiagonal A B W g n hs X modes E b 1 u)
    (hAbs : ∀ x : Native, Integrable (fun t => Base t*pDensity t x) SpectralMeasure) :
    Integrable (fun z : Index × (S).Point => Weight z.1*Density z.1 z.2) ((SpectralMeasure).prod Area) := by
  let d := fun t : Index => (K).indicator (fun x : (S).Point => pDensity t ((Coord).symm x))
  let μ : Measure (S).Point := Area
  let σ : Measure Index := SpectralMeasure
  let a := fun t : Index => laplaceValue (traceMovingMultiplier b) (sourceTraceEnergy A B W g n hs X modes t)
  let m := traceMovingMultiplier b
  let : IsFiniteMeasure μ := ⟨lt_top_iff_ne_top.mpr (QuotientSurface.finite_area S)⟩
  let : SFinite σ := by unfold σ normalizedFullSpectralMeasure normalizedEisensteinMeasure; infer_instance
  have hEnergy : Measurable (sourceTraceEnergy A B W g n hs X modes) := by
    unfold sourceTraceEnergy
    exact Measurable.sumElim (measurable_of_countable _) (by fun_prop)
  have ha : Measurable a := (laplaceValue_continuous m).measurable.comp hEnergy
  have haRange (t : Index) : a t ∈ Icc 0 m.endpoint := by
    apply (laplaceValue_range m _ ?_).1
    cases t with
    | inl j => exact hModes j
    | inr j => change 0 ≤ 1/4+j.2^2; positivity
  have hB : Measurable Base := ((Polynomial.X*(1:Polynomial ℝ)).continuous.measurable).comp ha
  have hW : Measurable Weight := ((Polynomial.X*p).continuous.measurable).comp ha
  have hBase_eq (t : Index) : Base t = a t := by
    change (Polynomial.X*(1:Polynomial ℝ)).eval (a t) = a t
    simp
  have hBasePos (t : Index) : 0 ≤ Base t := by rw [hBase_eq]; exact (haRange t).1
  obtain ⟨C,hC⟩ := (isCompact_Icc (a := (0:ℝ)) (b := m.endpoint)).image
    p.continuous |>.isBounded.exists_norm_le
  have hDom (t : Index) : |Weight t| ≤ C*Base t := by
    change |(Polynomial.X*p).eval (a t)| ≤ _
    rw [Polynomial.eval_mul,Polynomial.eval_X,abs_mul,abs_of_nonneg (haRange t).1,hBase_eq,mul_comm C]
    exact mul_le_mul_of_nonneg_left (by
      rw [← Real.norm_eq_abs]
      exact hC _ ⟨a t,haRange t,rfl⟩) (haRange t).1
  have hd : Measurable (Function.uncurry d) := by
    let f := fun j x => u j ((Coord).symm x)
    let e := actualEisensteinOnSource A B W g n hs X E
    have hK := (actual_truncation_area A B W g n hs X Y hY).1
    have hF (j : δ) : Measurable (f j) := (hU j).comp (Coord).symm.continuous.measurable
    have hEs (j : Fin n) : Measurable (Function.uncurry (e j)) :=
      actualEisenstein_joint_measurable A B W g n hs X E hIdent hE j
    exact squared_spectral_density_measurable n f e K hK hF hEs
  have hdNN (t : Index) (x : (S).Point) : 0 ≤ d t x := by
    unfold d nativeBruinTraceDensity
    exact indicator_nonneg (fun _ _ => Complex.normSq_nonneg _) x
  let : DiscreteTopology Γ := source_lift_discrete S Lift
  obtain ⟨M,hM,hBound⟩ := source_positive_bruin_diagonal_bound A B W g n hs X b Y hY
  have hTruncated (x : (S).Point) : Integrable (fun t => Base t*d t x) σ ∧
      (∫ t, Base t*d t x ∂σ) ≤ M := by
    by_cases hx : x ∈ K
    · let y : Native := (Coord).symm x
      obtain ⟨z,hz⟩ := OrbitSurface.projection_surjective Γ y
      have hProj : (S).project z = x := by
        rw [← sourceIsometry_projection S (hc g n X) Lift z,hz]
        exact (Coord).apply_symm_apply x
      have h := hBound z (by rwa [hProj])
      have hInt : (∫ t : Index, Base t*pDensity t y ∂σ) ≤ M := by
        rw [← hz,← hBruin z]
        exact (le_abs_self _).trans h
      simpa only [d,indicator_of_mem hx,y] using And.intro (hAbs y) hInt
    · simp only [d,indicator_of_notMem hx,mul_zero,integrable_fun_zero,integral_zero,hM,and_self]
  have hI := integrable_product_of_positive_spectral_dominance σ μ Base Weight d
    hB hW hd hBasePos hdNN C M hDom hTruncated
  have hAE (j : δ) : (sourceTraceEigenvector A B W g n hs X (modes j) : (S).Point → ℂ) =ᵐ[μ]
      fun x => u j ((Coord).symm x) :=
    sourceTraceEigenvector_ae_native A B W g n hs X (modes j) (u j) (hu j)
  have hEq : ∀ᵐ x ∂μ, ∀ t, d t x = Density t x := by
    filter_upwards [ae_all_iff.mpr hAE] with x hx
    intro t
    change (K).indicator (fun z => pDensity t ((Coord).symm z)) x = _
    unfold sourceTraceDensity
    by_cases h : x ∈ K
    · rw [indicator_of_mem h,indicator_of_mem h]
      cases t with
      | inl j => exact congrArg Complex.normSq (hx j).symm
      | inr j => rfl
    · rw [indicator_of_notMem h,indicator_of_notMem h]
  apply hI.congr
  filter_upwards [(Measure.quasiMeasurePreserving_snd (μ := σ) (ν := μ)).ae hEq] with z hz
  exact congrArg (fun v : ℝ => Weight z.1*v) (hz z.1)

end WP.V5.AmbientSpectral
