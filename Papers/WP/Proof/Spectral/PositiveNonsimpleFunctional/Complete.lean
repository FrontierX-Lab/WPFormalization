import Papers.WP.Proof.Spectral.PositiveNonsimpleFunctional.Continuity
import Papers.WP.Proof.External.SourceIdentifiedIntrinsicFibre
import Papers.WP.Proof.Coefficients.V5SimpleWaistBounds.Repetition
import Papers.WP.Proof.Spectral.Huang.RecordSource.FillingCutoffIndependence

/-! Finite all-(a,k) assembly for the literal nonsimple functional. This
core uses only the exact narrow intrinsic classical proposition;
the source-facing whole theorem below applies its independently approved leaf. -/
noncomputable section
set_option autoImplicit false
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency.types false
open scoped BigOperators Topology
universe u v w
namespace WP.V5.Stage1.NonsimpleFunctional
open WP WP.External WP.V5.Spectral Set Filter MeasureTheory
variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  (M : HuangBorderedModuliFamily.{u,v,w} G)
  {H : HyperbolicCurveGeometry.{u,v,w} G}
  {A : WP.External.HyperbolicPacking.AmbientRealization H}
  {hc : WP.V5.Local.Joint.CompleteAmbient A} {B0 : WP.V5.Local.Joint.SourceBundle A hc}
  {W0 : WP.V5.Local.WPSource.ClassicalWPSource B0}
  {Slices : WP.V5.Local.BorderedSource.ClassicalBorderedSlices W0}
  {N : WP.V5.Local.BorderedSource.NativeBorderedFamilySource Slices M}
  (hreg : ClassicalIntrinsicFibreTarget W0 Slices M N)
include hreg

/-- A finite comparison set, derived from actual filling support below.
It does not occur in the definition of the full nonsimple functional. -/
def finiteTypeSet (T : ℝ) : Finset (ℕ×ℕ) :=
  (Finset.range (⌊2*T/Real.pi⌋₊+3)).product (Finset.range (⌊2*T/Real.pi⌋₊+3))

theorem typeFunctional_zero_complexity (a k : ℕ) (hs : Stable 0 (a+k)) (hk : 1≤k)
    (f : ℝ→ℝ) (T B : ℝ) (hf : HuangTest f T B)
    (hlarge : 2*T/Real.pi<(carrierComplexity 0 a k : ℝ)) (lam : ℝ) :
    typeFunctional M a k hs lam f T=0 := by
  have hz := (rawFibre_support M hreg a k hs hk f T B hf).2 hlarge
  unfold typeFunctional
  have hi : (∫L : Fin k→ℝ,normalizedFibre M a k hs L f T*capWeight P G lam L)=0 := by
    apply integral_eq_zero_of_ae
    exact Eventually.of_forall (fun L=>by
      simp only [normalizedFibre,hz,mul_zero,zero_mul,Pi.zero_apply])
  rw [hi,mul_zero]

/-- EVERY type outside the produced finite set is exactly zero, uniformly
in density. No large-type tail or target result is an input field. -/
theorem typeContribution_zero_off_finite (f : ℝ→ℝ) (T B : ℝ) (hf : HuangTest f T B)
    (q : ℕ×ℕ) (hq : q∉finiteTypeSet T) (lam : ℝ) :
    typeContribution M q lam f T=0 := by
  unfold typeContribution
  split_ifs with h
  · have hn : ¬(q.1<⌊2*T/Real.pi⌋₊+3 ∧ q.2<⌊2*T/Real.pi⌋₊+3) := by
      intro hh
      exact hq (Finset.mem_product.mpr ⟨Finset.mem_range.mpr hh.1,Finset.mem_range.mpr hh.2⟩)
    have hm : ⌊2*T/Real.pi⌋₊+1≤carrierComplexity 0 q.1 q.2 := by
      unfold carrierComplexity
      omega
    have hmr : (⌊2*T/Real.pi⌋₊ : ℝ)+1≤(carrierComplexity 0 q.1 q.2 : ℝ) := by exact_mod_cast hm
    exact typeFunctional_zero_complexity M hreg q.1 q.2 h.1 h.2 f T B hf
      ((Nat.lt_floor_add_one (2*T/Real.pi)).trans_le hmr) lam
  · rfl

theorem nonsimpleFunctional_eq_finite (f : ℝ→ℝ) (T B : ℝ) (hf : HuangTest f T B) (lam : ℝ) :
    nonsimpleFunctional M lam f T=
      ∑q∈finiteTypeSet T,typeContribution M q lam f T := by
  unfold nonsimpleFunctional
  exact tsum_eq_sum (fun q hq=>typeContribution_zero_off_finite M hreg f T B hf q hq lam)

/-- The original signed infinite type series genuinely converges; the
Bochner/tsum defaults are not used to claim finiteness. -/
theorem nonsimpleFunctional_hasSum (f : ℝ→ℝ) (T B : ℝ) (hf : HuangTest f T B) (lam : ℝ) :
    HasSum (fun q : ℕ×ℕ => typeContribution M q lam f T)
      (nonsimpleFunctional M lam f T) := by
  rw [nonsimpleFunctional_eq_finite M hreg f T B hf lam]
  exact hasSum_sum_of_ne_finset_zero (fun q hq=>typeContribution_zero_off_finite M hreg f T B hf q hq lam)

/-- All stable planar types are retained, including a=0. Continuity is on
ALL positive finite densities, not only a chosen compact λ interval. -/
theorem nonsimpleFunctional_continuousOn (f : ℝ→ℝ) (T B : ℝ) (hf : HuangTest f T B) :
    ContinuousOn (fun lam : ℝ=>nonsimpleFunctional M lam f T) (Ioi (0 : ℝ)) := by
  have he : (fun lam : ℝ=>nonsimpleFunctional M lam f T)=
      (fun lam : ℝ=>∑q∈finiteTypeSet T,typeContribution M q lam f T) :=
    funext (nonsimpleFunctional_eq_finite M hreg f T B hf)
  rw [he]
  apply continuousOn_finsetSum
  intro q _
  unfold typeContribution
  split_ifs with h
  · exact typeFunctional_continuousOn M hreg q.1 q.2 h.1 h.2 f T B hf
  · exact continuousOn_const

/-- No extra density hypothesis is needed on a fixed positive compact. -/
theorem nonsimpleFunctional_uniformContinuousOn_compact (f : ℝ→ℝ) (T B : ℝ)
    (hf : HuangTest f T B) (a b : ℝ) (ha : 0<a) :
    UniformContinuousOn (fun lam : ℝ=>nonsimpleFunctional M lam f T) (Icc a b) :=
  isCompact_Icc.uniformContinuousOn_of_continuous
    ((nonsimpleFunctional_continuousOn M hreg f T B hf).mono (fun _ h=>ha.trans_le h.1))

omit hreg

/-- SOURCE-FACING own result: only the faithful SAME-G normal source and
native core/boundary dictionary are premises. The exact independent intrinsic
classical input is APPLIED here, never assumed as an Ω result or a broad
ambient orbital interface. All λ>0 and a=0 remain in their original ranges. -/
theorem nonsimple_functional_finite_continuous_source
    (W0 : WP.V5.Local.WPSource.ClassicalWPSource B0)
    (Slices : WP.V5.Local.BorderedSource.ClassicalBorderedSlices W0)
    (N : WP.V5.Local.BorderedSource.NativeBorderedFamilySource Slices M)
    (f : ℝ→ℝ) (T B : ℝ) (hf : HuangTest f T B) :
    (∀(a k : ℕ)(hs : Stable 0 (a+k)),1≤k → ∀(L : Fin k→ℝ)(hL : ∀i,0<L i),
      Integrable (fun X=>huangFillingOrbital (M.realize 0 a k hs L hL X) f T)
        (G.wpMeasure 0 (a+k) (carrierBoundaryLengths a L))) ∧
    (∀(a k : ℕ)(hs : Stable 0 (a+k)),1≤k →
      Measurable (fun L : Fin k→ℝ=>rawFibre M a k hs L f T)) ∧
    (∀(a k : ℕ)(hs : Stable 0 (a+k)),1≤k → ∀lam : ℝ,0<lam →
      Integrable (fun L : Fin k→ℝ=>normalizedFibre M a k hs L f T*capWeight P G lam L) volume) ∧
    (∃s : Finset (ℕ×ℕ),∀lam : ℝ,0<lam → ∀q∉s,typeContribution M q lam f T=0) ∧
    (∀lam : ℝ,0<lam → HasSum (fun q : ℕ×ℕ=>typeContribution M q lam f T)
      (nonsimpleFunctional M lam f T)) ∧
    ContinuousOn (fun lam : ℝ=>nonsimpleFunctional M lam f T) (Ioi (0 : ℝ)) ∧
    (∀a b : ℝ,0<a → UniformContinuousOn (fun lam : ℝ=>nonsimpleFunctional M lam f T) (Icc a b)) := by
  have hr := Classical.intrinsic_fibre_source W0 Slices M N
  refine ⟨?_,?_,?_,⟨finiteTypeSet T,?_⟩,?_,?_,?_⟩
  · intro a k hs hk L hL
    exact ((hr.choose_spec.2 0 a k hs hk f T B hf).2 L hL).1
  · intro a k hs hk
    exact rawFibre_measurable M hr a k hs hk f T B hf
  · intro a k hs hk lam hlam
    exact weightedFibre_integrable M hr a k hs hk f T B hf lam hlam
  · intro lam _hlam q hq
    exact typeContribution_zero_off_finite M hr f T B hf q hq lam
  · intro lam _hlam
    exact nonsimpleFunctional_hasSum M hr f T B hf lam
  · exact nonsimpleFunctional_continuousOn M hr f T B hf
  · intro a b ha
    exact nonsimpleFunctional_uniformContinuousOn_compact M hr f T B hf a b ha

/-- Original even smooth compact source class. The supporting T and bound B
are PRODUCED before all densities; Cutoff.nonsimpleFunctional_cutoff_independent
shows that this is the same literal functional for every supporting choice. -/
theorem nonsimple_functional_smooth_source
    (W0 : WP.V5.Local.WPSource.ClassicalWPSource B0)
    (Slices : WP.V5.Local.BorderedSource.ClassicalBorderedSlices W0)
    (N : WP.V5.Local.BorderedSource.NativeBorderedFamilySource Slices M)
    (f : ℝ→ℝ) (hsmooth : ContDiff ℝ (⊤ : ℕ∞) f)
    (hcompact : HasCompactSupport f) (heven : Function.Even f) :
    ∃T B : ℝ,0<T ∧ 0<B ∧ HuangTest f T B ∧
      (∀lam : ℝ,0<lam → HasSum (fun q : ℕ×ℕ=>typeContribution M q lam f T)
        (nonsimpleFunctional M lam f T)) ∧
      ContinuousOn (fun lam : ℝ=>nonsimpleFunctional M lam f T) (Ioi (0 : ℝ)) ∧
      (∀a b : ℝ,0<a → UniformContinuousOn (fun lam : ℝ=>nonsimpleFunctional M lam f T) (Icc a b)) := by
  obtain ⟨T,B,hT,hB,hbound,hzero⟩ :=
    WP.V5.CoefficientsVolume.SimpleWaist.compact_test_bounds f hsmooth.continuous hcompact
  have hsupport : ∀t : ℝ,T < |t| → f t=0 := by
    intro t ht
    by_cases hp : 0≤t
    · exact hzero t (by simpa only [abs_of_nonneg hp] using ht)
    · rw [←heven t]
      exact hzero (-t) (by simpa only [abs_of_neg (lt_of_not_ge hp)] using ht)
  have hf : HuangTest f T B :=
    ⟨zero_le_one.trans hT,hB.le,hsmooth.continuous.measurable,heven,hbound,hsupport⟩
  obtain ⟨_hwp,_hmeas,_houter,_hfinite,hsum,hcont,huc⟩ :=
    nonsimple_functional_finite_continuous_source M W0 Slices N f T B hf
  exact ⟨T,B,zero_lt_one.trans_le hT,hB,hf,hsum,hcont,huc⟩

end WP.V5.Stage1.NonsimpleFunctional
