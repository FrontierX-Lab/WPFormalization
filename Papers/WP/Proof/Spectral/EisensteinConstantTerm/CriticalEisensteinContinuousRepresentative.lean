import Papers.WP.Proof.Spectral.EisensteinConstantTerm.CompactEisensteinPairing

/-! The continued original Eisenstein series has its actual continuous
spatial representative at every critical parameter. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory Metric
open scoped MatrixGroups UpperHalfPlane ENNReal Topology

namespace WP.V5.Stage1.RegularizedHeat.EisensteinConstantTerm

open WP.Geometry.HyperbolicModel WP.V5.Task2.CriticalMoving
open WP.V5.Stage1.RegularizedHeat.SourceProposal ActualOperator PartialSpectral

variable (Γ : Subgroup SL(2,ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
  (C : Cusps.CuspAtlas Γ)

local notation "Q" => ActualPDE.Surface Γ
local notation "μ" => ActualPDE.surfaceArea Γ
local notation "V" => ActualPDE.L2Space Γ

/-- Equality of the pointwise normalized original Eisenstein series and
the genuine graph representative at the center of its critical germ. -/
theorem original_critical_eisenstein_continuous_representative
    (hG : GraphSingleValued (closedDifferentialGraph Γ)) (hArea : μ univ≠⊤)
    (E : Fin C.count→ℂ→Q→ℂ) (hE : EisensteinIdentification Γ C E)
    (j : Fin C.count) {T Y : ℝ} (hT : ∀ i, C.height i<T) (hYT : T+1≤Y) (hY : 0<Y)
    (hDeep : 1/(2*Real.sinh (1/4))<Y)
    (s₀ : ℂ) (hs₀ : s₀.re=1/2) :
    ∃ (w : V×V) (β : Fin C.count→ℂ) (u : Q→ℂ),
      w∈(laplacian Γ hG).graph ∧ Continuous u ∧ u=ᵐ[μ] (w.1 : Q→ℂ) ∧
      ∀ p : Q, E j s₀ p = u p+originalIncomingCuspWave Γ C j s₀ T p+
        ∑ i, β i*originalIncomingCuspWave Γ C i (1-s₀) T p := by
  let A := laplacian Γ hG
  obtain ⟨B,P,F,hB,hPM,hForce,hGraph,hZero,hEq,hRight⟩ :=
    exists_original_meromorphic_scattering_family Γ C hG hArea E hE hT hYT hY hDeep
  let β (s : ℂ) (i : Fin C.count) := B s i j
  let Pj (s : ℂ) := P s j
  have hGj (s : ℂ) := (hGraph s).mono fun _ h => h j
  obtain ⟨W,hW,hWg⟩ := original_critical_eisenstein_graph_and_coefficients_extend Γ C hG hArea
    E hE j hT hYT hY hDeep F (fun i s => (hForce i s).1) β (fun i => hB i j)
    Pj (hPM j) hGj (fun s => hZero s j) (fun s => hEq s j) (hRight j) s₀ hs₀
  obtain ⟨ℓ,hℓ,hℓg⟩ := exists_meromorphic_graph_eisenstein_point_evaluations Γ C hG hArea
    E hE j hT β (fun i => hB i j) Pj (hPM j) hGj (hRight j)
  let G (s : ℂ) := (W s).1
  have hG₀ : AnalyticAt ℂ G s₀ := analyticAt_fst.comp hW
  have hWG : G s₀ ∈ A.graph := by
    apply (laplacian_isClosed Γ hG).mem_of_tendsto (b := 𝓝[≠] s₀) hG₀.continuousAt.continuousWithinAt
    filter_upwards [hGj s₀,hWg] with s hs he
    change (W s).1 ∈ A.graph
    rw [←congrArg Prod.fst he]
    exact hs
  obtain ⟨u,hu,hU⟩ := actual_graph_pair_has_continuous_representative Γ hG (G s₀) hWG
  refine ⟨G s₀,(W s₀).2,u,hWG,hu,hU,?_⟩
  intro p
  let M (s : ℂ) := ℓ p (G s)+originalIncomingCuspWave Γ C j s T p+
    ∑ i,(W s).2 i*originalIncomingCuspWave Γ C i (1-s) T p
  have hCoef (i : Fin C.count) : AnalyticAt ℂ (fun s => (W s).2 i) s₀ := by
    let K : (V×V)×(Fin C.count→ℂ) →L[ℂ] ℂ :=
      (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.snd ℂ _ _)
    exact (K.analyticAt (W s₀)).comp hW
  have hM : AnalyticAt ℂ M s₀ := (((ℓ p).analyticAt (G s₀)).comp hG₀).add
      (original_incoming_cusp_wave_analyticAt Γ C j (hT j) p s₀) |>.add
    (Finset.analyticAt_fun_sum Finset.univ fun i _ => (hCoef i).mul
      ((original_incoming_cusp_wave_analyticAt Γ C i (hT i) p (1-s₀)).comp
        (analyticAt_const.sub analyticAt_id)))
  have hNear : M =ᶠ[𝓝[≠] s₀] (fun s => E j s p) := by
    filter_upwards [hWg,hℓg p s₀] with s hs he
    simpa only [M,G,←hs] using he
  have hEM : E j s₀ p=M s₀ := tendsto_nhds_unique
    (hE.2.2.1 j p s₀ hs₀).continuousAt.continuousWithinAt
    (hM.continuousAt.continuousWithinAt.congr' hNear)
  rw [hEM]
  exact congrArg (fun x : ℂ => x+originalIncomingCuspWave Γ C j s₀ T p+
    ∑ i,(W s₀).2 i*originalIncomingCuspWave Γ C i (1-s₀) T p) (hℓ p _ hWG u hu hU)

/-- Every pointwise critical Eisenstein row is continuous in the actual
original quotient variable, including at the central parameter. -/
theorem original_critical_eisenstein_spatial_continuous
    (hG : GraphSingleValued (closedDifferentialGraph Γ)) (hArea : μ univ≠⊤)
    (E : Fin C.count→ℂ→Q→ℂ) (hE : EisensteinIdentification Γ C E)
    (j : Fin C.count) {s : ℂ} (hs : s.re=1/2) : Continuous (E j s) := by
  obtain ⟨T₀,hT₀⟩ := (finite_range C.height).bddAbove
  let T := T₀+1
  have hT (i : Fin C.count) : C.height i<T :=
    (hT₀ ⟨i,rfl⟩).trans_lt (lt_add_one _)
  let Y := max (T+1) (1/(2*Real.sinh (1/4)))+1
  have hY : 0<Y := (by positivity : 0<1/(2*Real.sinh (1/4))).trans
    ((le_max_right _ _).trans_lt (lt_add_one _))
  obtain ⟨w,β,u,_,hu,_,hRead⟩ :=
    original_critical_eisenstein_continuous_representative Γ C hG hArea E hE j hT
      ((le_max_left _ _).trans (le_add_of_nonneg_right zero_le_one)) hY
      ((le_max_right _ _).trans_lt (lt_add_one _)) s hs
  have hWave (i : Fin C.count) (z : ℂ) : Continuous (originalIncomingCuspWave Γ C i z T) :=
    continuous_of_zeroExtendedLift_continuousOn Γ
      (original_incoming_cusp_wave_smooth Γ C i z (hT i)).continuousOn
  rw [funext hRead]
  exact (hu.add (hWave j s)).add (continuous_finsetSum _ fun i _ => continuous_const.mul (hWave i (1-s)))

/-- The actual pointwise critical series is measurable jointly in its
real spectral parameter and original spatial variable. -/
theorem original_critical_eisenstein_joint_measurable
    (hG : GraphSingleValued (closedDifferentialGraph Γ)) (hArea : μ univ≠⊤)
    (E : Fin C.count→ℂ→Q→ℂ) (hE : EisensteinIdentification Γ C E)
    (j : Fin C.count) :
    Measurable (fun p : ℝ×Q => E j (1/2+(p.1:ℂ)*Complex.I) p.2) := by
  let s (r : ℝ) := (1/2:ℂ)+(r:ℂ)*Complex.I
  have hs (r : ℝ) : (s r).re=1/2 := by simp [s,Complex.add_re,Complex.mul_re]
  have hC : Continuous s := continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
  apply measurable_uncurry_of_continuous_of_measurable (u := fun r x => E j (s r) x)
  · intro x
    apply continuous_iff_continuousAt.mpr
    intro r
    exact (hE.2.2.1 j x (s r) (hs r)).continuousAt.comp hC.continuousAt
  · exact fun r => (original_critical_eisenstein_spatial_continuous Γ C hG hArea E hE j (hs r)).measurable

end WP.V5.Stage1.RegularizedHeat.EisensteinConstantTerm
