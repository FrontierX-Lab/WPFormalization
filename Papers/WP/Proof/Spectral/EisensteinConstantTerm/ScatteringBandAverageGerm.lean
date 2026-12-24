import Papers.WP.Proof.Spectral.EisensteinConstantTerm.ScatteringGraphAverageIdentification
import Papers.WP.Proof.Spectral.EisensteinConstantTerm.CuspCutoffBandProfile
import Papers.WP.Proof.Spectral.EisensteinConstantTerm.MeromorphicResidualIdentity

/-! The angular mean of the continued graph remainder in the original
smooth cusp band is the exact complementary cutoff of its two waves. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000

open Set Filter MeasureTheory Metric
open scoped MatrixGroups UpperHalfPlane ENNReal Topology BigOperators

namespace WP.V5.Stage1.RegularizedHeat.EisensteinConstantTerm

open WP.Geometry.HyperbolicModel WP.V5.Task2.CriticalMoving
open WP.V5.Stage1.RegularizedHeat.SourceProposal WP.V5.Stage1.DenseCuspZero WP.V5.Stage1.FermiCollar
open ActualOperator PartialSpectral

variable (Γ : Subgroup SL(2,ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
  (C : Cusps.CuspAtlas Γ)

local notation "Q" => ActualPDE.Surface Γ
local notation "μ" => ActualPDE.surfaceArea Γ
local notation "V" => ActualOperator.H Γ

/-- The actual graph horocycle functional agrees on every meromorphic
germ with the complementary cutoff of the original incoming and outgoing
constant terms in its physical width-one chart. -/
theorem exists_original_scattering_band_average_germ
    (hG : GraphSingleValued (closedDifferentialGraph Γ)) (hArea : μ univ≠⊤)
    {E : Fin C.count → ℂ → Q → ℂ} (hE : EisensteinIdentification Γ C E)
    (i j : Fin C.count) {T Y : ℝ} (hT : ∀ l, C.height l<T)
    (hYT : T+1≤Y) (hY : 0<Y) (hDeep : 1/(2*Real.sinh (1/4))<Y)
    (y : {y : ℝ // 0<y}) (hy : C.height i<y.val)
    (β : ℂ → Fin C.count → ℂ) (hβ : ∀ l, Meromorphic (fun s => β s l))
    (P : ℂ → V×V) (hP : Meromorphic P)
    (hPgraph : ∀ a : ℂ, ∀ᶠ s in 𝓝[≠] a, P s∈(laplacian Γ hG).graph)
    (hPzero : ∀ s, (P s).1∈originalZeroMeanAtlasSubspace Γ C hArea Y hDeep)
    (hRight : ∀ᶠ s in 𝓝 (1+Complex.I : ℂ),
      ((P s).1 : Q→ℂ) =ᵐ[μ] (E j s-originalIncomingCuspWave Γ C j s T-
        ∑ l,β s l • originalIncomingCuspWave Γ C l (1-s) T)) :
    ∃ L : (V×V) →L[ℂ] ℂ,
      (∀ (r : V×V), r∈(laplacian Γ hG).graph → ∀ u : Q→ℂ, Continuous u →
        u=ᵐ[μ] (r.1 : Q→ℂ) →
        L r=∫ t in Icc (0:ℝ) 1, u (Cusps.horocyclePoint Γ (C.scaling i) t y)) ∧
      ∀ s₀ : ℂ, (fun s => L (P s)) =ᶠ[𝓝[≠] s₀]
        fun s => (1-(Real.smoothTransition (y.val-T):ℂ))*
          ((if i=j then (y.val:ℂ)^s else 0)+β s i*(y.val:ℂ)^(1-s)) := by
  classical
  let A := laplacian Γ hG
  let p (t : ℝ) := Cusps.horocyclePoint Γ (C.scaling i) t y
  let χ : ℂ := Real.smoothTransition (y.val-T)
  let M (s : ℂ) := (if i=j then (y.val:ℂ)^s else 0)+β s i*(y.val:ℂ)^(1-s)
  obtain ⟨K,hK⟩ := exists_actual_graph_horocycle_average Γ hG hArea (C.scaling i) y
  obtain ⟨L,hL,_⟩ := exists_extension_norm_eq A.graph K
  have hEval (r : V×V) (hr : r∈A.graph) (u : Q→ℂ) (hu : Continuous u)
      (he : u=ᵐ[μ] (r.1 : Q→ℂ)) :
      L r=∫ t in Icc (0:ℝ) 1, u (p t) := by
    let r₀ : A.graph := ⟨r,hr⟩
    exact (hL r₀).trans (hK r₀ u hu he)
  have hp : Continuous p := by
    apply (OrbitSurface.continuous_projection Γ).comp
    apply (isometry_smul ℍ (C.scaling i)).continuous.comp
    apply UpperHalfPlane.isEmbedding_coe.continuous_iff.mpr
    change Continuous (fun t : ℝ => (t:ℂ)+(y.val:ℂ)*Complex.I)
    exact Complex.continuous_ofReal.add continuous_const
  let a : ℂ := 1+Complex.I
  have ha : a.re=1 := by norm_num [a,Complex.add_re]
  have hNear : ∀ᶠ s in 𝓝 a, s≠a → P s∈A.graph ∧
      ((P s).1 : Q→ℂ) =ᵐ[μ] (E j s-originalIncomingCuspWave Γ C j s T-
        ∑ l,β s l • originalIncomingCuspWave Γ C l (1-s) T) := by
    filter_upwards [eventually_nhdsWithin_iff.mp (hPgraph a),hRight] with s hs hR hne
    exact ⟨hs hne,hR⟩
  obtain ⟨r,hr,hR⟩ := eventually_nhds_iff_ball.mp hNear
  let b := a+(r/2:ℝ)
  have hb : 1<b.re := by dsimp only [b]; rw [Complex.add_re,ha,Complex.ofReal_re]; linarith
  have hbBall : b∈ball a r := by
    rw [mem_ball,dist_eq_norm]
    change ‖a+(r/2:ℝ)-a‖<r
    rw [add_sub_cancel_left,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (half_pos hr)]
    exact half_lt_self hr
  have hbNear : ∀ᶠ s in 𝓝 b, s∈ball a r ∧ 1<s.re :=
    (show ∀ᶠ s in 𝓝 b, s∈ball a r from isOpen_ball.mem_nhds hbBall).and
      (Complex.continuous_re.continuousAt.eventually_const_lt hb)
  have hLocal (s : ℂ) (hs : s∈ball a r ∧ 1<s.re) : L (P s)=(1-χ)*M s := by
    have hne : s≠a := fun h => by rw [h,ha] at hs; exact (lt_irrefl 1) hs.2
    obtain ⟨hg,hAe⟩ := hR s hs.1 hne
    let w := originalIncomingCuspWave Γ C j s T
    let v := ∑ l,β s l • originalIncomingCuspWave Γ C l (1-s) T
    let u := E j s-w-v
    have hEC : Continuous (E j s) := continuous_of_zeroExtendedLift_continuousOn Γ
      (initial_eisenstein_zeroExtendedLift_continuousOn Γ C E hE j s hs.2)
    have hWave (l : Fin C.count) (z : ℂ) : Continuous (originalIncomingCuspWave Γ C l z T) :=
      continuous_of_zeroExtendedLift_continuousOn Γ
        (original_incoming_cusp_wave_smooth Γ C l z (hT l)).continuousOn
    have hv (x : Q) : v x=∑ l,β s l*originalIncomingCuspWave Γ C l (1-s) T x := by
      simp only [v,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    have hvC : Continuous v := by
      rw [funext hv]
      exact continuous_finsetSum _ fun l _ => continuous_const.mul (hWave l (1-s))
    have hu : Continuous u := (hEC.sub (hWave j s)).sub hvC
    have huL : MemLp u 2 μ := (memLp_congr_ae hAe).mp (Lp.memLp _)
    have hEqL : huL.toLp u=(P s).1 := Lp.ext (huL.coeFn_toLp.trans hAe.symm)
    have hZ : HasZeroTailMeans C Y⁻¹ u :=
      (mem_original_zero_mean_atlas_subspace_iff Γ C hArea Y⁻¹ (by simpa only [inv_inv] using hDeep) u huL).1
        (by simpa only [inv_inv,hEqL] using hPzero s)
    have hPoint (x : Q) : E j s x=u x+w x+
        ∑ l, β s l*originalIncomingCuspWave Γ C l (1-s) T x := by
      rw [←hv]
      change E j s x=E j s x-w x-v x+w x+v x
      abel
    have hScat := original_initial_scattering_eq_outgoing_of_zero_means Γ C hE i j s hs.2
      hT hYT hY (β s) u hu hZ hPoint
    have hEM := initial_eisenstein_constant_term Γ C i j E hE s hs.2 y
    rw [hScat] at hEM
    have hWI := original_incoming_cusp_wave_band_average Γ C i j s (hT j) y hy
    have hVI : (∫ t in Icc (0:ℝ) 1, v (p t)) = β s i * incomingCuspRadialProfile (1-s) T y.val := by
      simp_rw [hv]
      rw [integral_finsetSum]
      · have hRow (l : Fin C.count) :
            (∫ t in Icc (0:ℝ) 1, β s l*originalIncomingCuspWave Γ C l (1-s) T (p t))=
              β s l*(if i=l then incomingCuspRadialProfile (1-s) T y.val else 0) := by
          rw [integral_const_mul]
          exact congrArg (fun u : ℂ => β s l*u)
            (original_incoming_cusp_wave_band_average Γ C i l (1-s) (hT l) y hy)
        simp only [hRow,mul_ite,mul_zero]
        simp
      · intro l _
        exact ((continuous_const.mul ((hWave l (1-s)).comp hp)).continuousOn.integrableOn_compact isCompact_Icc)
    have hEI : IntegrableOn (fun t => E j s (p t)) (Icc (0:ℝ) 1) :=
      (hEC.comp hp).continuousOn.integrableOn_compact isCompact_Icc
    have hWInt : IntegrableOn (fun t => w (p t)) (Icc (0:ℝ) 1) :=
      ((hWave j s).comp hp).continuousOn.integrableOn_compact isCompact_Icc
    have hVInt : IntegrableOn (fun t => v (p t)) (Icc (0:ℝ) 1) :=
      (hvC.comp hp).continuousOn.integrableOn_compact isCompact_Icc
    rw [hEval (P s) hg u hu hAe.symm]
    change (∫ t in Icc (0:ℝ) 1, E j s (p t)-w (p t)-v (p t))=_
    have hDrop₁ := integral_sub hEI hWInt
    have hDrop₂ := integral_sub (hEI.sub hWInt) hVInt
    simp only [Pi.sub_apply] at hDrop₁ hDrop₂
    rw [hDrop₂,hDrop₁,hVI]
    change (∫ t in Icc (0:ℝ) 1, E j s (Cusps.horocyclePoint Γ (C.scaling i) t y)) -
      (∫ t in Icc (0:ℝ) 1, originalIncomingCuspWave Γ C j s T
        (Cusps.horocyclePoint Γ (C.scaling i) t y)) - _=_
    rw [hEM,hWI]
    dsimp only [M,χ,incomingCuspRadialProfile]
    split_ifs <;> ring
  let D (s : ℂ) := L (P s)-(1-χ)*M s
  have hDA : Meromorphic D := by
    intro s
    have hN : (y.val:ℂ)≠0 := Complex.ofReal_ne_zero.mpr y.property.ne'
    have hi : AnalyticAt ℂ (fun z : ℂ => (y.val:ℂ)^z) s := by
      simp_rw [Complex.cpow_def_of_ne_zero hN]
      simp only [Complex.exp_eq_exp_ℂ]
      exact (NormedSpace.exp_analytic (𝕂:=ℂ) _).comp (analyticAt_const.mul analyticAt_id)
    have ho : AnalyticAt ℂ (fun z : ℂ => (y.val:ℂ)^(1-z)) s := by
      simp_rw [Complex.cpow_def_of_ne_zero hN]
      simp only [Complex.exp_eq_exp_ℂ]
      exact (NormedSpace.exp_analytic (𝕂:=ℂ) _).comp
        (analyticAt_const.mul (analyticAt_const.sub analyticAt_id))
    have hFirst : AnalyticAt ℂ (fun z : ℂ => if i=j then (y.val:ℂ)^z else 0) s := by
      by_cases h : i=j <;> simp [h,hi,analyticAt_const]
    have hM : MeromorphicAt M s := hFirst.meromorphicAt.fun_add ((hβ i s).fun_mul ho.meromorphicAt)
    exact (meromorphicAt_linear_test L (hP s)).fun_sub (analyticAt_const.meromorphicAt.fun_mul hM)
  have hD₀ : D=ᶠ[𝓝 b] 0 := hbNear.mono fun s hs => sub_eq_zero.mpr (hLocal s hs)
  refine ⟨L,hEval,?_⟩
  intro s₀
  exact (meromorphic_residual_eventually_zero D hDA b hD₀ s₀).mono fun s hs => sub_eq_zero.mp hs

end WP.V5.Stage1.RegularizedHeat.EisensteinConstantTerm
