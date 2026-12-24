import Papers.WP.Proof.Spectral.EisensteinConstantTerm.AnalyticRightIdentification
import Papers.WP.Proof.Spectral.EisensteinConstantTerm.CompleteFormResidual
import Papers.WP.Proof.Spectral.EisensteinConstantTerm.MeromorphicEisensteinGraph
import Mathlib.Analysis.Meromorphic.Order

/-! Continuous evaluation of the actual closed graph identifies the
meromorphic reconstruction with the prescribed wave at every original point. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000

open Filter Set MeasureTheory
open scoped Topology MatrixGroups UpperHalfPlane ENNReal ContDiff BigOperators

namespace WP.V5.Stage1.RegularizedHeat.EisensteinConstantTerm

open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps WP.V5.Task2.CriticalMoving
open WP.V5.Stage1.RegularizedHeat.SourceProposal ActualOperator PartialSpectral

variable (Γ : Subgroup SL(2,ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
  (C : Cusps.CuspAtlas Γ)

local notation "Q" => ActualPDE.Surface Γ
local notation "μ" => ActualPDE.surfaceArea Γ
local notation "V" => ActualOperator.H Γ

/-- Every original graph pair has a genuine continuous representative for
its original physical L² component. -/
theorem actual_graph_pair_has_continuous_representative
    (hG : GraphSingleValued (closedDifferentialGraph Γ)) (p : V×V)
    (hp : p ∈ (laplacian Γ hG).graph) :
    ∃ u : Q→ℂ, Continuous u ∧ u=ᵐ[μ] (p.1 : Q→ℂ) := by
  let h0 := compactCoreGraph_singleValued Γ
  let L := minimalLaplacian Γ h0
  have hA : laplacian Γ hG = L.adjoint := laplacian_eq_maximal Γ h0 hG
  have hL : L.graph=compactCoreGraph Γ := operatorFromGraph_graph _ h0
  have hDense : Dense (L.domain : Set V) := compactCoreGraph_dense Γ
  rw [hA,LinearPMap.adjoint_graph_eq_graph_adjoint hDense,hL] at hp
  exact actual_adjoint_pair_has_continuous_representative Γ p.1 p.2 hp

/-- The actual graph gives a pointwise meromorphic wave with the original
normalization on the nonreal source neighbourhood. -/
theorem exists_meromorphic_graph_point_evaluations_near_source
    (hG : GraphSingleValued (closedDifferentialGraph Γ)) (hArea : μ univ≠⊤)
    (j : Fin C.count) {T : ℝ} (hT : ∀ i, C.height i<T)
    (U : ℂ → Q → ℂ) (hU : ∀ s, 1/2 < s.re → s.im ≠ 0 → Continuous (U s))
    (β : ℂ → Fin C.count → ℂ) (hβ : ∀ i, Meromorphic (fun s => β s i))
    (P : ℂ → V×V) (hP : Meromorphic P)
    (hPgraph : ∀ s₀ : ℂ, ∀ᶠ s in 𝓝[≠] s₀, P s ∈ (laplacian Γ hG).graph)
    (hRight : ∀ᶠ s in 𝓝 (1+Complex.I : ℂ),
      ((P s).1 : Q→ℂ) =ᵐ[μ] (U s-originalIncomingCuspWave Γ C j s T-
        ∑ i,β s i • originalIncomingCuspWave Γ C i (1-s) T)) :
    ∃ L : Q → V×V →L[ℂ] ℂ,
      (∀ (p : Q) (r : V×V), r∈(laplacian Γ hG).graph → ∀ u : Q→ℂ, Continuous u →
        u=ᵐ[μ] (r.1 : Q→ℂ) → L p r=u p) ∧
      (∀ p : Q, Meromorphic (fun s => L p (P s) + originalIncomingCuspWave Γ C j s T p +
        ∑ i,β s i * originalIncomingCuspWave Γ C i (1-s) T p)) ∧
      ∀ p : Q, (fun s => L p (P s) + originalIncomingCuspWave Γ C j s T p +
        ∑ i,β s i * originalIncomingCuspWave Γ C i (1-s) T p) =ᶠ[𝓝[≠] (1+Complex.I : ℂ)]
        (fun s => U s p) := by
  classical
  let A := laplacian Γ hG
  have hL (p : Q) := exists_actual_graph_point_evaluation Γ hG hArea p
  choose L hL using hL
  have hExt (p : Q) := exists_extension_norm_eq A.graph (L p)
  choose ℓ hℓ _ using hExt
  have hEval (p : Q) (r : V×V) (hr : r∈A.graph) (u : Q→ℂ) (hu : Continuous u)
      (hU : u=ᵐ[μ] (r.1 : Q→ℂ)) : ℓ p r=u p := by
    let r' : A.graph := ⟨r,hr⟩
    exact (hℓ p r').trans (hL p r' u hu hU)
  have hM (p : Q) : Meromorphic (fun s => ℓ p (P s) + originalIncomingCuspWave Γ C j s T p +
      ∑ i,β s i * originalIncomingCuspWave Γ C i (1-s) T p) := fun s => by
    have hb (i : Fin C.count) : AnalyticAt ℂ (fun z => originalIncomingCuspWave Γ C i (1-z) T p) s :=
      (original_incoming_cusp_wave_analyticAt Γ C i (hT i) p (1-s)).comp
        (analyticAt_const.sub analyticAt_id)
    exact ((meromorphicAt_linear_test (ℓ p) (hP s)).fun_add
      (original_incoming_cusp_wave_analyticAt Γ C j (hT j) p s).meromorphicAt).fun_add
        (MeromorphicAt.fun_sum fun i _ => (hβ i s).fun_mul (hb i).meromorphicAt)
  refine ⟨ℓ,hEval,hM,fun p => ?_⟩
  let Vary (s : ℂ) := ℓ p (P s) + originalIncomingCuspWave Γ C j s T p +
    ∑ i,β s i * originalIncomingCuspWave Γ C i (1-s) T p
  let a : ℂ := 1+Complex.I
  have haR : 1/2<a.re := by norm_num [a,Complex.add_re]
  have haI : a.im≠0 := by norm_num [a,Complex.add_im]
  have hReNear : ∀ᶠ s : ℂ in 𝓝 a, 1/2<s.re :=
    (isOpen_lt continuous_const Complex.continuous_re).mem_nhds haR
  have hImNear : ∀ᶠ s : ℂ in 𝓝 a, s.im≠0 :=
    (isOpen_ne_fun Complex.continuous_im continuous_const).mem_nhds haI
  have hAgree : Vary =ᶠ[𝓝[≠] a] (fun s => U s p) := by
    filter_upwards [hReNear.filter_mono nhdsWithin_le_nhds,hImNear.filter_mono nhdsWithin_le_nhds,
      hRight.filter_mono nhdsWithin_le_nhds,hPgraph a] with s hs hIm hAe hG'
    let b := originalIncomingCuspWave Γ C j s T
    let c (i : Fin C.count) := originalIncomingCuspWave Γ C i (1-s) T
    let w := U s-b-∑ i,β s i • c i
    have hEcont := hU s hs hIm
    have hb : Continuous b := continuous_of_zeroExtendedLift_continuousOn Γ
      (original_incoming_cusp_wave_smooth Γ C j s (hT j)).continuousOn
    have hc (i : Fin C.count) : Continuous (c i) := continuous_of_zeroExtendedLift_continuousOn Γ
      (original_incoming_cusp_wave_smooth Γ C i (1-s) (hT i)).continuousOn
    have hSum : Continuous (∑ i, β s i • c i) := by
      rw [show (∑ i, β s i • c i) = (fun q => ∑ i,(β s i • c i) q) by
        funext q; exact Finset.sum_apply q _ _]
      exact continuous_finsetSum Finset.univ fun i _ => (hc i).const_smul (β s i)
    have he := hEval p (P s) hG' w ((hEcont.sub hb).sub hSum) hAe.symm
    change ℓ p (P s)+b p+∑ i,β s i*c i p=U s p
    rw [he]
    simp only [w,Pi.sub_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    ring
  exact hAgree

/-- On each punctured neighbourhood, the same bounded native graph point
evaluators identify the meromorphic expression with the original wave. -/
theorem exists_meromorphic_graph_eisenstein_point_evaluations
    (hG : GraphSingleValued (closedDifferentialGraph Γ)) (hArea : μ univ≠⊤)
    (E : Fin C.count → ℂ → Q → ℂ) (hE : EisensteinIdentification Γ C E)
    (j : Fin C.count) {T : ℝ} (hT : ∀ i, C.height i<T)
    (β : ℂ → Fin C.count → ℂ) (hβ : ∀ i, Meromorphic (fun s => β s i))
    (P : ℂ → V×V) (hP : Meromorphic P)
    (hPgraph : ∀ s₀ : ℂ, ∀ᶠ s in 𝓝[≠] s₀, P s ∈ (laplacian Γ hG).graph)
    (hRight : ∀ᶠ s in 𝓝 (1+Complex.I : ℂ),
      ((P s).1 : Q→ℂ) =ᵐ[μ] (E j s-originalIncomingCuspWave Γ C j s T-
        ∑ i,β s i • originalIncomingCuspWave Γ C i (1-s) T)) :
    ∃ L : Q → V×V →L[ℂ] ℂ,
      (∀ (p : Q) (r : V×V), r∈(laplacian Γ hG).graph → ∀ u : Q→ℂ, Continuous u →
        u=ᵐ[μ] (r.1 : Q→ℂ) → L p r=u p) ∧
      ∀ (p : Q) (s₀ : ℂ),
        (fun s => L p (P s) + originalIncomingCuspWave Γ C j s T p +
          ∑ i,β s i * originalIncomingCuspWave Γ C i (1-s) T p) =ᶠ[𝓝[≠] s₀] (fun s => E j s p) := by
  have hU (s : ℂ) (hs : 1/2 < s.re) (hIm : s.im ≠ 0) : Continuous (E j s) := by
    obtain ⟨hS,_,_⟩ := original_eisenstein_nonreal_right_smooth Γ C j hG E hE hArea s hs hIm (hT j)
    exact continuous_of_zeroExtendedLift_continuousOn Γ hS.continuousOn
  obtain ⟨L,hEval,hML,hSeed⟩ :=
    exists_meromorphic_graph_point_evaluations_near_source Γ C hG hArea j hT (E j) hU
      β hβ P hP hPgraph hRight
  refine ⟨L,hEval,fun p s₀ => ?_⟩
  let Vary (s : ℂ) := L p (P s) + originalIncomingCuspWave Γ C j s T p +
    ∑ i,β s i * originalIncomingCuspWave Γ C i (1-s) T p
  let a : ℂ := 1+Complex.I
  have hV : Meromorphic Vary := hML p
  have hAgree : Vary =ᶠ[𝓝[≠] a] (fun s => E j s p) := hSeed p
  have hM : MeromorphicOn (Vary-(fun s => E j s p)) univ := fun s hs =>
    (hV s).sub (hE.2.1 j p hs).meromorphicAt
  have hTop : meromorphicOrderAt (Vary-(fun s => E j s p)) a=⊤ := by
    apply meromorphicOrderAt_eq_top_iff.mpr
    filter_upwards [hAgree] with z hz
    exact sub_eq_zero.mpr hz
  filter_upwards [meromorphicOrderAt_eq_top_iff.mp
    (hM.meromorphicOrderAt_eq_top_of_isPreconnected isPreconnected_univ (mem_univ a) (mem_univ s₀) hTop)] with z hz
  exact sub_eq_zero.mp hz

#print axioms actual_graph_pair_has_continuous_representative
#print axioms exists_meromorphic_graph_eisenstein_point_evaluations

end WP.V5.Stage1.RegularizedHeat.EisensteinConstantTerm
