import Papers.WP.Proof.Spectral.Huang.AmbientSource.OriginalSpectralDiagonal

/-! Measurability of the actual truncated Eisenstein columns follows
from their existing ordinary analytic identification and spatial continuity. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w d
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.AmbientSpectral

open WP.External WP.External.HyperbolicPacking WP.V5.Local WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.RegularizedHeat.SourceProposal
open WP.V5.Spectral.HuangContinuous
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Wrappers
open Set Metric Filter MeasureTheory TopologicalSpace

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} (A : AmbientRealization H)
  {hc : CompleteAmbient A} (B : SourceBundle A hc) (W : ClassicalWPSource B)
  (g n : ℕ) (hs : WP.Stable g n) (X : G.Moduli g n (fun _ => 0))

local notation "Surface" => BorderedGeometry.surface (AmbientRealization.model A g n X)
local notation "Area" => QuotientSurface.area Surface
local notation "Lift" => sourceLift W g n hs X
local notation "Γ" => SL2Lift.group (sourceLift W g n hs X)
local notation "Coord" => sourceIsometry Surface (hc g n X) Lift
local notation "CuspSource" => ClassicalWPTypeSource.sourceCusps (ClassicalWPSource.typeData W g n hs) X

variable (E : SourceEisensteinSections A B W g n hs X)

/-- The critical-line sections are jointly measurable on frequency and
physical position using ordinary scalar holomorphy and spatial continuity. -/
theorem actualEisenstein_joint_measurable
    (hIdent : EisensteinIdentification Γ (CuspSource).atlas E)
    (hE : ∀ j r, Continuous (actualEisensteinOnSource A B W g n hs X E j r)) (j : Fin n) :
    Measurable (fun z : ℝ × (Surface).Point => actualEisensteinOnSource A B W g n hs X E j z.1 z.2) := by
  apply measurable_uncurry_of_continuous_of_measurable
    (u := actualEisensteinOnSource A B W g n hs X E j)
  · intro x
    apply continuous_iff_continuousAt.mpr
    intro r
    let s := fun t : ℝ => (1/2:ℂ)+(t:ℂ)*Complex.I
    have hLine : (s r).re = 1/2 := by norm_num [s,Complex.add_re,Complex.mul_re]
    let e := Coord
    have hAnal := hIdent.2.2.1 ((CuspSource).labels j) (e.symm x) (s r) hLine
    have hS : Continuous s := by unfold s; fun_prop
    exact hAnal.continuousAt.comp hS.continuousAt
  · exact fun r => (hE j r).measurable

private theorem retainedLpFamily_stronglyMeasurable {α β : Type*}
    [MeasurableSpace α] [MeasurableSpace β] (μ : Measure β) [SFinite μ]
    [TopologicalSpace.SeparableSpace (Lp ℂ 2 μ)]
    (f : α → β → ℂ) (hf : Measurable (Function.uncurry f))
    (hLp : ∀ r, MemLp (f r) 2 μ)
    (hNorm : ∀ v : Lp ℂ 2 μ, ‖v‖^2 = ∫ x, Complex.normSq (v x) ∂μ) :
    StronglyMeasurable (fun r => (hLp r).toLp (f r)) := by
  let L := Lp ℂ 2 μ
  let V : α → L := fun r => (hLp r).toLp (f r)
  let : MeasurableSpace L := borel L
  let : BorelSpace L := ⟨rfl⟩
  have hDist (v : L) : Measurable (fun r => dist (V r) v) := by
    let fV := (Lp.aestronglyMeasurable v).mk v
    have hV : Measurable fV := (Lp.aestronglyMeasurable v).stronglyMeasurable_mk.measurable
    have hF : Measurable (fun z : α × β => Complex.normSq (f z.1 z.2 - fV z.2)) := by
      simp only [Complex.normSq_eq_norm_sq]
      exact (hf.sub (hV.comp measurable_snd)).norm.pow_const 2
    have hInt : Measurable (fun r => ∫ x, Complex.normSq (f r x - fV x) ∂μ) :=
      hF.stronglyMeasurable.integral_prod_right'.measurable
    have hEq (r : α) : dist (V r) v = Real.sqrt (∫ x, Complex.normSq (f r x - fV x) ∂μ) := by
      have hIntegral : (∫ x, Complex.normSq (f r x - fV x) ∂μ) = ‖V r-v‖^2 := by
        rw [hNorm]
        apply integral_congr_ae
        filter_upwards [(hLp r).coeFn_toLp, Lp.coeFn_sub (V r) v,
          (Lp.aestronglyMeasurable v).ae_eq_mk] with x hx hSub hRep
        change (V r) x = f r x at hx
        rw [hSub,Pi.sub_apply,hx,hRep]
      rw [hIntegral,dist_eq_norm,Real.sqrt_sq (norm_nonneg _)]
    rw [show (fun r => dist (V r) v) = _ from funext hEq]
    exact Real.continuous_sqrt.measurable.comp hInt
  apply Measurable.stronglyMeasurable
  apply measurable_of_isOpen
  intro U hU
  let T : Set (Set L) := {s | ∃ v : L, ∃ r : ℝ, s = ball v r ∧ s ⊆ U}
  have hCover : ⋃₀ T = U := by
    apply Subset.antisymm
    · exact sUnion_subset fun s hs => by obtain ⟨_,_,_,h⟩ := hs; exact h
    · intro v hv
      obtain ⟨r,hr,h⟩ := Metric.isOpen_iff.mp hU v hv
      exact mem_sUnion.mpr ⟨ball v r,⟨v,r,rfl,h⟩,mem_ball_self hr⟩
  obtain ⟨D,hD,hDT,hDu⟩ := isOpen_sUnion_countable T fun s hs => by
    obtain ⟨v,r,rfl,_⟩ := hs
    exact isOpen_ball
  rw [← hCover,← hDu,preimage_sUnion]
  apply MeasurableSet.biUnion hD
  intro s hs
  obtain ⟨v,r,rfl,_⟩ := hDT hs
  exact measurableSet_lt (hDist v) measurable_const

/-- For the actual compact common cutoff, no separately postulated
strong measurability of the Eisenstein columns is needed. -/
theorem retainedEisensteinVector_stronglyMeasurable
    (hIdent : EisensteinIdentification Γ (CuspSource).atlas E)
    (hE : ∀ j r, Continuous (actualEisensteinOnSource A B W g n hs X E j r))
    (Y : ℝ) (hY : 1 ≤ Y) (j : Fin n) :
    StronglyMeasurable (fun r : ℝ => retainedEisensteinVector A B W g n hs X E Y hY j r (hE j r)) := by
  let e := sourceNativeL2Equiv Surface (hc g n X) Lift
  let : Fact ((2 : ENNReal) ≠ ⊤) := ⟨by norm_num⟩
  let : TopologicalSpace.SeparableSpace (ActualPDE.L2Space Γ) := inferInstance
  let : TopologicalSpace.SeparableSpace (Lp ℂ 2 Area) := e.surjective.denseRange.separableSpace e.continuous
  let : IsFiniteMeasure Area := ⟨lt_top_iff_ne_top.mpr (QuotientSurface.finite_area Surface)⟩
  let K := truncation A B W g n hs X Y
  let f := fun r => K.indicator (actualEisensteinOnSource A B W g n hs X E j r)
  have hK : MeasurableSet K := (actual_truncation_area A B W g n hs X Y hY).1
  have hf : Measurable (Function.uncurry f) := by
    change Measurable ((Prod.snd ⁻¹' K).indicator
      (fun z : ℝ × (Surface).Point => actualEisensteinOnSource A B W g n hs X E j z.1 z.2))
    exact (actualEisenstein_joint_measurable A B W g n hs X E hIdent hE j).indicator (measurable_snd hK)
  exact retainedLpFamily_stronglyMeasurable Area f hf
    (fun r => actual_eisenstein_restricted_memLp A B W g n hs X E Y hY j r (hE j r))
    (source_lp_norm_sq_integral A g n X)

variable {δ : Type d} [MeasurableSpace δ] [MeasurableSingletonClass δ] [Countable δ]

/-- The normalized spectral family has measurable Hilbert columns on the
same physical L² used in the exact trace. -/
theorem sourceTraceColumn_aestronglyMeasurable
    (hIdent : EisensteinIdentification Γ (CuspSource).atlas E)
    (hE : ∀ j r, Continuous (actualEisensteinOnSource A B W g n hs X E j r))
    (modes : δ → SourceTraceEigenmode A B W g n hs X)
    (Y : ℝ) (hY : 1 ≤ Y) :
    AEStronglyMeasurable (sourceTraceColumn A B W g n hs X modes E hE Y hY)
      (normalizedFullSpectralMeasure (δ := δ) n) := by
  let L := Lp ℂ 2 Area
  let e := sourceNativeL2Equiv Surface (hc g n X) Lift
  let : Fact ((2 : ENNReal) ≠ ⊤) := ⟨by norm_num⟩
  let : TopologicalSpace.SeparableSpace (ActualPDE.L2Space Γ) := inferInstance
  let : TopologicalSpace.SeparableSpace L := e.surjective.denseRange.separableSpace e.continuous
  let : MeasurableSpace L := borel L
  let : BorelSpace L := ⟨rfl⟩
  apply Measurable.aestronglyMeasurable
  apply Measurable.sumElim
  · exact measurable_of_countable _
  · apply measurable_from_prod_countable_right
    intro j
    exact (retainedEisensteinVector_stronglyMeasurable A B W g n hs X E hIdent hE Y hY j).measurable

end WP.V5.AmbientSpectral
