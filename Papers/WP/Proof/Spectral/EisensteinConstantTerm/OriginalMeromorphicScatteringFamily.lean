import Papers.WP.Proof.Spectral.EisensteinConstantTerm.MeromorphicEisensteinGraph
import Papers.WP.Proof.Spectral.EisensteinConstantTerm.MeromorphicLeadingVector

/-! The finite original scattering family uses a single physical forcing
for each native cusp, shared across all incoming columns. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3400000

open Filter Set MeasureTheory Matrix
open scoped Topology MatrixGroups UpperHalfPlane ENNReal BigOperators

namespace WP.V5.Stage1.RegularizedHeat.EisensteinConstantTerm

open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps WP.V5.Task2.CriticalMoving
open WP.V5.Stage1.RegularizedHeat.SourceProposal ActualOperator PartialSpectral WP.V5.Stage1.DenseCuspZero

variable (Γ : Subgroup SL(2,ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
  (C : Cusps.CuspAtlas Γ)

local notation "Q" => ActualPDE.Surface Γ
local notation "μ" => ActualPDE.surfaceArea Γ
local notation "V" => ActualOperator.H Γ
local notation "D" => closedCoreFormGraph (univ : Set Q)
local notation "J" => originalCompleteFormMass Γ
local notation "M" => Matrix (Fin C.count) (Fin C.count) ℂ

/-- Simultaneous actual meromorphic scattering columns use one shared cusp force. -/
theorem exists_meromorphic_scattering_family_of_actual_right_waves
    (hG : GraphSingleValued (closedDifferentialGraph Γ)) (hArea : μ univ≠⊤)
    {T Y : ℝ} (hT : ∀ i, C.height i<T) (hYT : T+1≤Y) (hY : 0<Y)
    (hDeep : 1/(2*Real.sinh (1/4))<Y)
    (U₀ : Fin C.count → ℂ → Q → ℂ)
    (hU₀ : ∀ j s, 1/2 < s.re → s.im ≠ 0 →
      ContDiffOn ℝ (⊤ : ℕ∞) (ActualPDE.zeroExtendedLift Γ (U₀ j s))
        UpperHalfPlane.upperHalfPlaneSet ∧
      (∀ z : ℍ, ActualPDE.positiveHyperbolicExpression Γ (U₀ j s) z =
        s*(1-s)*U₀ j s (OrbitSurface.projection Γ z)) ∧
      MemLp (U₀ j s-originalIncomingCuspWave Γ C j s T) 2 μ) :
    ∃ (B : ℂ → M) (P : ℂ → Fin C.count → V×V) (F : Fin C.count → ℂ → V),
      (∀ i j, Meromorphic (fun s => B s i j)) ∧
      (∀ j, Meromorphic (fun s => P s j)) ∧
      (∀ i s, AnalyticAt ℂ (F i) s ∧
        (F i s : Q→ℂ) =ᵐ[μ] explicitActualCuspForce Γ C i s T) ∧
      (∀ s₀ : ℂ, ∀ᶠ s in 𝓝[≠] s₀, ∀ j, P s j ∈ (laplacian Γ hG).graph) ∧
      (∀ s j, (P s j).1 ∈ originalZeroMeanAtlasSubspace Γ C hArea Y hDeep) ∧
      (∀ s j, (P s j).2=(s*(1-s)) • (P s j).1-F j s-∑ i,B s i j • F i (1-s)) ∧
      ∀ j, ∀ᶠ s in 𝓝 (1+Complex.I : ℂ),
        ((P s j).1 : Q→ℂ) =ᵐ[μ] (U₀ j s-originalIncomingCuspWave Γ C j s T-
          ∑ i,B s i j • originalIncomingCuspWave Γ C i (1-s) T) := by
  classical
  let Z := originalZeroMeanAtlasForm Γ C hArea Y hDeep
  have hF (i : Fin C.count) := exists_entire_actual_cusp_force Γ C i hArea (hT i)
  choose F hFA hF using hF
  have hg (j : Fin C.count) := exists_meromorphic_actual_smooth_wave_graph_remainder Γ C hG hArea
    j hT hYT hY hDeep (U₀ j) (hU₀ j)
  choose β W Fc hB hW hFc hGraph hRight using hg
  let B (s : ℂ) : M := fun i j => β j s i
  let eig (s : ℂ) := s*(1-s)
  let U (s : ℂ) (j : Fin C.count) := J (W j s : D)
  let P (s : ℂ) (j : Fin C.count) : V×V :=
    (U s j,eig s • U s j-F j s-∑ i,B s i j • F i (1-s))
  have hFcEq (j i : Fin C.count) (s : ℂ) : Fc j i s=F i s :=
    Lp.ext ((hFc j i s).2.trans (hF i s).symm)
  refine ⟨B,P,F,fun i j => hB j i,?_,fun i s => ⟨hFA i s,hF i s⟩,?_,?_,fun _ _ => rfl,hRight⟩
  · intro j s
    have hJ : MeromorphicAt (fun z => U z j) s :=
      meromorphicAt_linear_test ((J).comp Z.subtypeL) (hW j s)
    have hEig : AnalyticAt ℂ eig s := analyticAt_id.mul (analyticAt_const.sub analyticAt_id)
    have hOut (i : Fin C.count) : AnalyticAt ℂ (fun z => F i (1-z)) s :=
      (hFA i (1-s)).comp (analyticAt_const.sub analyticAt_id)
    have hP₂ := ((hEig.meromorphicAt.fun_smul hJ).fun_sub (hFA j s).meromorphicAt).fun_sub
      (MeromorphicAt.fun_sum (s := Finset.univ) fun i _ => (hB j i s).fun_smul (hOut i).meromorphicAt)
    exact meromorphicAt_original_pair hJ hP₂
  · intro s₀
    apply eventually_all.mpr
    intro j
    filter_upwards [hGraph j s₀] with s hs
    simpa only [P,U,eig,B,hFcEq] using hs
  · intro s j
    exact (W j s).property

/-- A single original matrix of outgoing coefficients and original graph
remainders represents all the prescribed incoming Eisenstein columns. -/
theorem exists_original_meromorphic_scattering_family
    (hG : GraphSingleValued (closedDifferentialGraph Γ)) (hArea : μ univ≠⊤)
    (E : Fin C.count → ℂ → Q → ℂ) (hE : EisensteinIdentification Γ C E)
    {T Y : ℝ} (hT : ∀ i, C.height i<T) (hYT : T+1≤Y) (hY : 0<Y)
    (hDeep : 1/(2*Real.sinh (1/4))<Y) :
    ∃ (B : ℂ → M) (P : ℂ → Fin C.count → V×V) (F : Fin C.count → ℂ → V),
      (∀ i j, Meromorphic (fun s => B s i j)) ∧
      (∀ j, Meromorphic (fun s => P s j)) ∧
      (∀ i s, AnalyticAt ℂ (F i) s ∧
        (F i s : Q→ℂ) =ᵐ[μ] explicitActualCuspForce Γ C i s T) ∧
      (∀ s₀ : ℂ, ∀ᶠ s in 𝓝[≠] s₀, ∀ j, P s j ∈ (laplacian Γ hG).graph) ∧
      (∀ s j, (P s j).1 ∈ originalZeroMeanAtlasSubspace Γ C hArea Y hDeep) ∧
      (∀ s j, (P s j).2=(s*(1-s)) • (P s j).1-F j s-∑ i,B s i j • F i (1-s)) ∧
      ∀ j, ∀ᶠ s in 𝓝 (1+Complex.I : ℂ),
        ((P s j).1 : Q→ℂ) =ᵐ[μ] (E j s-originalIncomingCuspWave Γ C j s T-
          ∑ i,B s i j • originalIncomingCuspWave Γ C i (1-s) T) := by
  apply exists_meromorphic_scattering_family_of_actual_right_waves Γ C hG hArea hT hYT hY hDeep E
  intro j s hs hIm
  exact original_eisenstein_nonreal_right_smooth Γ C j hG E hE hArea s hs hIm (hT j)

#print axioms exists_original_meromorphic_scattering_family

end WP.V5.Stage1.RegularizedHeat.EisensteinConstantTerm
