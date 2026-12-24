import Papers.WP.Proof.Spectral.EisensteinConstantTerm.MeromorphicGraphPointwise
import Papers.WP.Proof.Spectral.EisensteinConstantTerm.InitialEisensteinAbsoluteConvergence
import Papers.WP.Proof.Spectral.EisensteinConstantTerm.MeromorphicLeadingVector
import Mathlib.Analysis.Meromorphic.NormalForm

/-! The actual meromorphic Eisenstein construction agrees with the original convergent series. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace WP.V5.Stage1.RegularizedHeat.EisensteinConstantTerm

open Filter Set MeasureTheory
open scoped _root_.Topology MatrixGroups UpperHalfPlane ENNReal ContDiff BigOperators
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps WP.V5.Task2.CriticalMoving
open WP.V5.Stage1.DenseCuspZero WP.V5.Stage1.RegularizedHeat.SourceProposal
open ActualOperator PartialSpectral

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
  (C : Cusps.CuspAtlas Γ)

local notation "Q" => ActualPDE.Surface Γ
local notation "μ" => ActualPDE.surfaceArea Γ
local notation "V" => ActualOperator.H Γ
local notation "D" => closedCoreFormGraph (univ : Set Q)
local notation "J" => originalCompleteFormMass Γ

/-- The actual width-one profile supplies the original convergent series on every lift. -/
theorem original_initial_eisenstein_identification :
    InitialEisensteinIdentification Γ C (originalInitialEisenstein Γ C) := by
  intro j s hs z
  exact ⟨summable_original_initialEisensteinTerm Γ C j s hs z,
    original_initialEisenstein_projection Γ C j s z⟩

private theorem original_pointwise_analytic_from_seed (e m : ℂ → ℂ) (he : Meromorphic e)
    (hm : ∀ s, s ∈ {s : ℂ | 1 < s.re} ∪ {s : ℂ | 1 / 2 < s.re ∧ 0 < s.im} →
      AnalyticAt ℂ m s)
    (hSeed : e =ᶠ[𝓝[≠] (1 + Complex.I : ℂ)] m) :
    ∀ s, 1 < s.re →
      AnalyticAt ℂ (toMeromorphicNFOn e univ) s ∧ toMeromorphicNFOn e univ s = m s := by
  let R : Set ℂ := {s : ℂ | 1 < s.re}
  let H : Set ℂ := {s : ℂ | 1 / 2 < s.re ∧ 0 < s.im}
  let a : ℂ := 1 + Complex.I
  have hR : Convex ℝ R := convex_halfSpace_re_gt _
  have hH : Convex ℝ H := (convex_halfSpace_re_gt _).inter (convex_halfSpace_im_gt _)
  have hConn : IsPreconnected (R ∪ H) :=
    IsPreconnected.union (2 + Complex.I : ℂ)
      (by norm_num [R, Complex.add_re]) (by norm_num [H, Complex.add_re, Complex.add_im])
      hR.isPreconnected hH.isPreconnected
  have ha : a ∈ R ∪ H := Or.inr (by norm_num [a, H, Complex.add_re, Complex.add_im])
  have hDiff : MeromorphicOn (e - m) (R ∪ H) := fun s hs =>
    (he s).sub (hm s hs).meromorphicAt
  have hOrder : meromorphicOrderAt (e - m) a = ⊤ :=
    meromorphicOrderAt_eq_top_iff.mpr <| hSeed.mono fun _ h => sub_eq_zero.mpr h
  have hNF := meromorphicNFOn_toMeromorphicNFOn e (univ : Set ℂ)
  intro s hs
  have hs' : s ∈ R ∪ H := Or.inl hs
  have hEq : e =ᶠ[𝓝[≠] s] m :=
    (meromorphicOrderAt_eq_top_iff.mp
      (hDiff.meromorphicOrderAt_eq_top_of_isPreconnected hConn ha hs' hOrder)).mono
        fun _ h => sub_eq_zero.mp h
  have hEN : MeromorphicOn e univ := fun z _ => he z
  have hEqNF := (hEN.toMeromorphicNFOn_eq_self_on_nhdsNE (mem_univ s)).trans hEq
  have hBoth := ((hNF (mem_univ s)).eventuallyEq_nhdsNE_iff_eventuallyEq_nhds
    (hm s hs').meromorphicNFAt).mp hEqNF
  exact ⟨(hm s hs').congr hBoth.symm, hBoth.eq_of_nhds⟩

set_option maxHeartbeats 4200000 in
-- The dependent cusp graph and pointwise normalization elaborate together here.
/-- On the original quotient, the graph construction gives a normal
meromorphic family with its exact initial coset series and initial holomorphy. -/
theorem exists_actual_meromorphic_initial_eisenstein
    (hG : GraphSingleValued (closedDifferentialGraph Γ)) (hArea : μ univ ≠ ⊤)
    {T Y : ℝ} (hT : ∀ i, C.height i < T) (hYT : T + 1 ≤ Y)
    (hY : 0 < Y) (hDeep : 1 / (2 * Real.sinh (1 / 4)) < Y) :
    ∃ E : Fin C.count → ℂ → Q → ℂ,
      InitialEisensteinIdentification Γ C E ∧
      (∀ j p, MeromorphicNFOn (fun s => E j s p) univ) ∧
      ∀ j p s, 1 < s.re → AnalyticAt ℂ (fun t => E j t p) s := by
  classical
  have hCol (j : Fin C.count) :
      ∃ e : Q → ℂ → ℂ, (∀ p, MeromorphicNFOn (e p) univ) ∧
        ∀ p s, 1 < s.re → AnalyticAt ℂ (e p) s ∧ e p s = originalInitialEisenstein Γ C j s p := by
    obtain ⟨u,β,W,F,hu,hβ,hW,hF,hGraph,hSeed⟩ :=
      exists_actual_resolvent_eisenstein_meromorphic_graph Γ C hG hArea j hT hYT hY hDeep
    let JZ := originalZeroMeanAtlasFormMass Γ C hArea Y hDeep
    let Λ (s : ℂ) := s * (1 - s)
    let R (s : ℂ) := JZ (W s)
    let B (s : ℂ) := Λ s • R s - F j s - ∑ i, β s i • F i (1 - s)
    let P (s : ℂ) : V × V := (R s, B s)
    have hR (s : ℂ) : MeromorphicAt R s := meromorphicAt_linear_test JZ (hW s)
    have hB (s : ℂ) : MeromorphicAt B s := by
      have hΛ : AnalyticAt ℂ Λ s := analyticAt_id.mul (analyticAt_const.sub analyticAt_id)
      have hF' (i : Fin C.count) : AnalyticAt ℂ (fun t => F i (1 - t)) s :=
        ((hF i (1 - s)).1).comp (analyticAt_const.sub analyticAt_id)
      exact ((hΛ.meromorphicAt.fun_smul (hR s)).sub (hF j s).1.meromorphicAt).sub
        (MeromorphicAt.fun_sum fun i _ => (hβ i s).fun_smul (hF' i).meromorphicAt)
    have hP : Meromorphic P := fun s => meromorphicAt_original_pair (hR s) (hB s)
    have hU (s : ℂ) (hs : 1 / 2 < s.re) (hi : s.im ≠ 0) : Continuous (u s) :=
      continuous_of_zeroExtendedLift_continuousOn Γ (hu s hs hi).1.continuousOn
    obtain ⟨L,_,hM,hMatch⟩ :=
      exists_meromorphic_graph_point_evaluations_near_source Γ C hG hArea j hT u hU
        β hβ P hP hGraph hSeed
    let e (p : Q) (s : ℂ) := L p (P s) + originalIncomingCuspWave Γ C j s T p +
      ∑ i, β s i * originalIncomingCuspWave Γ C i (1 - s) T p
    refine ⟨fun p => toMeromorphicNFOn (e p) univ,
      fun p => meromorphicNFOn_toMeromorphicNFOn (e p) univ, ?_⟩
    intro p s hs
    obtain ⟨m,hm,hValue⟩ :=
      exists_analytic_actual_pointwise_wave_on_resolvent Γ C j hG hArea (hT j) p
    have hA (s : ℂ) (hs : s ∈ {s : ℂ | 1 < s.re} ∪ {s : ℂ | 1 / 2 < s.re ∧ 0 < s.im}) :
        AnalyticAt ℂ m s := by
      rcases hs with h | h
      · exact hm s (initial_eisenstein_parameter_resolvent Γ hG s h)
      · exact hm s (actual_eisenstein_eigenvalue_resolvent Γ hG s h.1 h.2.ne')
    let a : ℂ := 1 + Complex.I
    have hRight : ∀ᶠ t : ℂ in 𝓝 a, 1 / 2 < t.re :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by norm_num [a, Complex.add_re])
    have hIm : ∀ᶠ t : ℂ in 𝓝 a, t.im ≠ 0 :=
      (isOpen_ne_fun Complex.continuous_im continuous_const).mem_nhds
        (by norm_num [a, Complex.add_im])
    have hME : e p =ᶠ[𝓝[≠] a] m := by
      filter_upwards [hMatch p, hRight.filter_mono nhdsWithin_le_nhds,
        hIm.filter_mono nhdsWithin_le_nhds] with t hEq hRe hi
      obtain ⟨hS,hPDE,hLp⟩ := hu t hRe hi
      exact hEq.trans (hValue t (actual_eisenstein_eigenvalue_resolvent Γ hG t hRe hi)
        (u t) hS hPDE hLp).symm
    obtain ⟨hAna,hNV⟩ := original_pointwise_analytic_from_seed (e p) m (hM p) hA hME s hs
    have hIni := original_initial_eisenstein_identification Γ C
    obtain ⟨hSmooth,hPDE⟩ :=
      original_initial_eisenstein_smooth_eigenfunction_of_initial Γ C
        (originalInitialEisenstein Γ C) hIni j s hs
    have hLp := initial_eisenstein_minus_incoming_memLp_of_initial Γ C
      (originalInitialEisenstein Γ C) hIni hArea j s hs (hT j)
    exact ⟨hAna, hNV.trans (hValue s (initial_eisenstein_parameter_resolvent Γ hG s hs)
      (originalInitialEisenstein Γ C j s) hSmooth hPDE hLp)⟩
  choose e hN hI using hCol
  let E (j : Fin C.count) (s : ℂ) (p : Q) := e j p s
  refine ⟨E, ?_, fun j p => hN j p, fun j p s hs => (hI j p s hs).1⟩
  intro j s hs z
  refine ⟨summable_original_initialEisensteinTerm Γ C j s hs z, ?_⟩
  exact (hI j (OrbitSurface.projection Γ z) s hs).2.trans
    (original_initialEisenstein_projection Γ C j s z)

#print axioms exists_actual_meromorphic_initial_eisenstein

end WP.V5.Stage1.RegularizedHeat.EisensteinConstantTerm
