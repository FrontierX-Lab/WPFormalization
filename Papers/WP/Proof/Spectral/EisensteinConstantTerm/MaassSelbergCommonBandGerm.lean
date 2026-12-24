import Papers.WP.Proof.Spectral.EisensteinConstantTerm.ScatteringBandAverageGerm
import Mathlib.Analysis.Analytic.Uniqueness

/-! The actual original height averages agree on one common parameter
ball, even though the meromorphic band probe is constructed per height. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory Metric
open scoped MatrixGroups UpperHalfPlane ENNReal Topology

namespace WP.V5.Stage1.RegularizedHeat.EisensteinConstantTerm

open WP.Geometry.HyperbolicModel WP.V5.Task2.CriticalMoving
open WP.V5.Stage1.RegularizedHeat.SourceProposal WP.V5.Stage1.FermiCollar
open ActualOperator PartialSpectral

variable (Γ : Subgroup SL(2,ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
  (C : Cusps.CuspAtlas Γ)

local notation "Q" => ActualPDE.Surface Γ
local notation "μ" => ActualPDE.surfaceArea Γ
local notation "V" => ActualPDE.L2Space Γ

/-- Simultaneous physical band means on the same connected germ ball.
The analytic identity extends every fixed-height probe to this ball. -/
theorem original_eisenstein_band_mean_on_germ_ball
    (hG : GraphSingleValued (closedDifferentialGraph Γ)) (hArea : μ univ≠⊤)
    {E : Fin C.count→ℂ→Q→ℂ} (hE : EisensteinIdentification Γ C E)
    (j : Fin C.count) {T Y : ℝ} (hT : ∀ i, C.height i<T)
    (hYT : T+1≤Y) (hY : 0<Y) (hDeep : 1/(2*Real.sinh (1/4))<Y)
    (β : ℂ→Fin C.count→ℂ) (hβ : ∀ i, Meromorphic (fun s => β s i))
    (P : ℂ→V×V) (hP : Meromorphic P)
    (hPgraph : ∀ a : ℂ, ∀ᶠ s in 𝓝[≠] a, P s∈(laplacian Γ hG).graph)
    (hPzero : ∀ s, (P s).1∈originalZeroMeanAtlasSubspace Γ C hArea Y hDeep)
    (hRight : ∀ᶠ s in 𝓝 (1+Complex.I:ℂ),
      ((P s).1 : Q→ℂ)=ᵐ[μ] (E j s-originalIncomingCuspWave Γ C j s T-
        ∑ l,β s l • originalIncomingCuspWave Γ C l (1-s) T))
    (W : ℂ→(V×V)×(Fin C.count→ℂ)) {s₀ : ℂ} {r : ℝ} (hr : 0<r)
    (hWA : AnalyticOnNhd ℂ W (ball s₀ r))
    (hWg : (fun s => (P s,β s))=ᶠ[𝓝[≠] s₀] W) :
    ∀ (s : ℂ), s∈ball s₀ r → (W s).1∈(laplacian Γ hG).graph →
      ∀ (u : Q→ℂ), Continuous u → u=ᵐ[μ] ((W s).1.1 : Q→ℂ) →
      ∀ (i : Fin C.count) (y : {y : ℝ // 0<y}), C.height i<y.val →
        (∫ t in Icc (0:ℝ) 1,u (Cusps.horocyclePoint Γ (C.scaling i) t y)) =
          (1-(Real.smoothTransition (y.val-T):ℂ))*
            ((if i=j then (y.val:ℂ)^s else 0)+(W s).2 i*(y.val:ℂ)^(1-s)) := by
  intro s hs hsg u hu hU i y hy
  obtain ⟨L,hEval,hL⟩ := exists_original_scattering_band_average_germ Γ C hG hArea hE
    i j hT hYT hY hDeep y hy β hβ P hP hPgraph hPzero hRight
  let ξ : ℂ := 1-(Real.smoothTransition (y.val-T):ℂ)
  let G (z : ℂ) := L (W z).1
  let Z (z : ℂ) := ξ*((if i=j then (y.val:ℂ)^z else 0)+(W z).2 i*(y.val:ℂ)^(1-z))
  have hGℂ : AnalyticOnNhd ℂ G (ball s₀ r) := by
    intro z hz
    exact (L.analyticAt _).comp (analyticAt_fst.comp (hWA z hz))
  have hZℂ : AnalyticOnNhd ℂ Z (ball s₀ r) := by
    intro z hz
    let D : (V×V)×(Fin C.count→ℂ) →L[ℂ]ℂ :=
      (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.snd ℂ _ _)
    have hCoef := (D.analyticAt (W z)).comp (hWA z hz)
    have hN : (y.val:ℂ)≠0 := Complex.ofReal_ne_zero.mpr y.property.ne'
    have hPow : ∀ z : ℂ, AnalyticAt ℂ (fun w : ℂ => (y.val:ℂ)^w) z := by
      intro z
      simp_rw [Complex.cpow_def_of_ne_zero hN]
      simp only [Complex.exp_eq_exp_ℂ]
      exact (NormedSpace.exp_analytic (𝕂:=ℂ) _).comp (analyticAt_const.mul analyticAt_id)
    have hi : AnalyticAt ℂ (fun w : ℂ => if i=j then (y.val:ℂ)^w else 0) z := by
      by_cases hij : i=j <;> simp [hij,hPow,analyticAt_const]
    exact analyticAt_const.mul (hi.add (hCoef.mul ((hPow (1-z)).comp (analyticAt_const.sub analyticAt_id))))
  have hNear : G=ᶠ[𝓝[≠] s₀] Z := by
    filter_upwards [hWg,hL s₀] with z hz he
    simpa only [G,Z,ξ,←hz] using he
  have hs₀ : s₀∈ball s₀ r := mem_ball_self hr
  have he := ((hGℂ s₀ hs₀).meromorphicNFAt.eventuallyEq_nhdsNE_iff_eventuallyEq_nhds
    (hZℂ s₀ hs₀).meromorphicNFAt).mp hNear
  have hAll := hGℂ.eqOn_of_preconnected_of_eventuallyEq hZℂ
    ((convex_ball s₀ r).isPreconnected) hs₀ he hs
  exact (hEval (W s).1 hsg u hu hU).symm.trans hAll

end WP.V5.Stage1.RegularizedHeat.EisensteinConstantTerm
