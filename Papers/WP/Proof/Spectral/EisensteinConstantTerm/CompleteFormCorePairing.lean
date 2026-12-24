import Papers.WP.Proof.Spectral.EisensteinConstantTerm.ZeroMeanAtlasForm
import Papers.WP.Proof.Spectral.CriticalMatching.CuspFourier.DenseCuspDirichletFormRayleigh
import Papers.WP.Proof.Spectral.OriginalRayleigh.Actual
import Papers.WP.Proof.Spectral.CriticalMatching.MarkedQuotientTransport.ActualLaplacianDescent

/-! The original complete form is paired with the original compact
differential operator on its actual compact-smooth core. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1900000

open Filter Set MeasureTheory InnerProductSpace
open scoped MatrixGroups UpperHalfPlane ENNReal Topology InnerProductSpace ComplexConjugate

namespace WP.V5.Stage1.RegularizedHeat.EisensteinConstantTerm

open WP.Geometry.HyperbolicModel WP.V5.Task2.CriticalMoving ActualOperator
open WP.V5.Stage1.CriticalTrials WP.V5.Stage1.DenseCuspZero WP.V5.Stage1.MarkedQuotientTransport
open WP.V5.DenseSpectral.ActualDualEnergy WP.V5.Stage1.FermiCollar.ClassicalTargets
open WP.V5.Spectral.OriginalRayleigh

variable (Γ : Subgroup SL(2,ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
  (hG : PartialSpectral.GraphSingleValued (closedDifferentialGraph Γ))

local notation "M" => (univ : Set (ActualPDE.Surface Γ))
local notation "D" => closedCoreFormGraph M
local notation "V" => CoreFormAmbient M
local notation "S" => smoothCoreFormGraph M
local notation "G" => compactCoreGraph Γ
local notation "H₀" => ActualOperator.H Γ

private def massOnAmbientForm : V →L[ℂ] H₀ :=
  (coreZeroExtension M).toContinuousLinearMap.comp (WithLp.fstL 2 ℂ (CoreL2 M) (CoreGradientL2 Γ))

local notation "m" => massOnAmbientForm Γ

include hG in
private theorem original_compact_core_mass_has_smooth_form (p : G) :
    ∃ x : S, m (x : V)=p.val.1 := by
  obtain ⟨f,g,hf,hg,hC,hP,hF,hG'⟩ := (compactCoreGraph_mem_iff Γ p.val).mp p.property
  have hInside : tsupport f ⊆ interior M := by simp
  have hE := actual_compact_smooth_weakEnergy_finite hG f hf hC
  obtain ⟨x,hX,hMass,_⟩ := exists_smoothCoreFormGraph_vector M f hf hC hInside hE
  refine ⟨⟨x,hX⟩,?_⟩
  change coreZeroExtension M x.fst = _
  rw [hMass,←hF]
  apply coreZeroExtension_toLp_of_supported M f hf.2
  exact Eventually.of_forall fun _ hx => False.elim (by simpa using hx)

private theorem original_smooth_form_mass_has_compact_core (x : S) :
    ∃ p : G, m (x : V)=p.val.1 := by
  obtain ⟨f,hf,hC,hInside,hMass,_⟩ := smoothCoreFormGraph_exists_test M x.property
  obtain ⟨g,_,_,hg,hP⟩ := exists_actual_compact_laplacian Γ f hf.1 hC
  have hp : (hf.2.toLp f,hg.toLp g) ∈ G :=
    (compactCoreGraph_mem_iff Γ _).mpr ⟨f,g,hf,hg,hC,hP,rfl,rfl⟩
  refine ⟨⟨(hf.2.toLp f,hg.toLp g),hp⟩,?_⟩
  change coreZeroExtension M (x : V).fst = _
  rw [hMass]
  apply coreZeroExtension_toLp_of_supported M f hf.2
  exact Eventually.of_forall fun _ hx => False.elim (by simpa using hx)

include hG in
private theorem original_compact_form_diag (x : S) (p : G) (hp : m (x : V)=p.val.1) :
    (⟪(x : V).snd,(x : V).snd⟫_ℂ).re=(⟪p.val.1,p.val.2⟫_ℂ).re := by
  have hpA : p.val ∈ (laplacian Γ hG).graph := by
    rw [laplacian_graph]
    exact (compactCoreGraph Γ).le_topologicalClosure p.property
  obtain ⟨d,hd,hv⟩ := (laplacian Γ hG).mem_graph_iff.mp hpA
  change (d : H₀)=p.val.1 at hd
  change laplacian Γ hG d=p.val.2 at hv
  have hQ := source_energy_eq_domain_inner Γ hG d
  rw [hd,hv] at hQ
  have hE := smoothCoreFormGraph_dual_energy M hG x.property
  change energy Γ hG (m (x : V)) = _ at hE
  rw [hp] at hE
  rw [hE,InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ)] at hQ
  have hNonneg := laplacian_nonnegative Γ hG d
  rw [hd,hv] at hNonneg
  apply le_antisymm
  · exact (ENNReal.ofReal_le_ofReal_iff hNonneg).mp hQ.le
  · have hXNonneg : 0 ≤ (⟪(x : V).snd,(x : V).snd⟫_ℂ).re := by
      change 0 ≤ RCLike.re (⟪(x : V).snd,(x : V).snd⟫_ℂ)
      exact inner_self_nonneg (𝕜 := ℂ)
    exact (ENNReal.ofReal_le_ofReal_iff hXNonneg).mp hQ.ge

include hG in
private theorem original_compact_form_cross (x y : S) (p q : G)
    (hp : m (x : V)=p.val.1) (hq : m (y : V)=q.val.1) :
    ⟪(y : V).snd,(x : V).snd⟫_ℂ=⟪q.val.1,p.val.2⟫_ℂ := by
  have hx := original_compact_form_diag Γ hG x p hp
  have hy := original_compact_form_diag Γ hG y q hq
  have hr := original_compact_form_diag Γ hG (y+x) (q+p) (by
    change m ((y : V)+(x : V))=q.val.1+p.val.1
    rw [map_add,hq,hp])
  have hi := original_compact_form_diag Γ hG (y+Complex.I • x) (q+Complex.I • p) (by
    change m ((y : V)+Complex.I • (x : V))=q.val.1+Complex.I • p.val.1
    rw [map_add,map_smul,hq,hp])
  change (⟪(y : V).snd+(x : V).snd,(y : V).snd+(x : V).snd⟫_ℂ).re =
    (⟪q.val.1+p.val.1,q.val.2+p.val.2⟫_ℂ).re at hr
  change (⟪(y : V).snd+Complex.I • (x : V).snd,(y : V).snd+Complex.I • (x : V).snd⟫_ℂ).re =
    (⟪q.val.1+Complex.I • p.val.1,q.val.2+Complex.I • p.val.2⟫_ℂ).re at hi
  have hSym : ⟪p.val.1,q.val.2⟫_ℂ = conj ⟪q.val.1,p.val.2⟫_ℂ := by
    rw [inner_conj_symm]
    exact (compactCoreGraph_green_symmetry Γ p.val q.val p.property q.property).symm
  have hGradSym : ⟪(x : V).snd,(y : V).snd⟫_ℂ =
      conj ⟪(y : V).snd,(x : V).snd⟫_ℂ := (inner_conj_symm _ _).symm
  apply Complex.ext
  · simp only [inner_add_left,inner_add_right,hGradSym,hSym,Complex.add_re,Complex.conj_re] at hr
    linarith
  · simp only [inner_add_left,inner_add_right,inner_smul_left,inner_smul_right,hGradSym,hSym,
      Complex.conj_I,Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,Complex.neg_im,Complex.neg_re,
      Complex.I_re,Complex.I_im,zero_mul,mul_zero,mul_one,one_mul,zero_sub,sub_zero,zero_add,
      add_zero,neg_neg,Complex.conj_re,Complex.conj_im] at hi
    linarith

include hG in
/-- Each original compact differential graph point is represented by the
actual full quotient closed form, tested against its complete form domain. -/
theorem original_compact_core_lifts_to_complete_form (p : G) :
    ∃ x : D, originalCompleteFormMass Γ x=p.val.1 ∧
      ∀ y : D, inner ℂ y x-inner ℂ (originalCompleteFormMass Γ y) (originalCompleteFormMass Γ x)=
        inner ℂ (originalCompleteFormMass Γ y) p.val.2 := by
  obtain ⟨x,hX⟩ := original_compact_core_mass_has_smooth_form Γ hG p
  let u : D := ⟨x.val,(smoothCoreFormGraph M).le_topologicalClosure x.property⟩
  refine ⟨u,hX,fun y => ?_⟩
  have hInner : inner ℂ (originalCompleteFormMass Γ y) (originalCompleteFormMass Γ u) =
      inner ℂ (coreFormProjection M y) (coreFormProjection M u) :=
    (coreZeroExtension M).inner_map_map (coreFormProjection M y) (coreFormProjection M u)
  rw [actualDirichletPolarization_inner M,hInner,add_sub_cancel_left]
  change inner ℂ (y : V).snd (x : V).snd = inner ℂ (m (y : V)) p.val.2
  obtain ⟨f,hF,hLim⟩ := exists_smoothCoreFormGraph_seq M y
  have hPair (n : ℕ) : inner ℂ (f n).snd (x : V).snd = inner ℂ (m (f n)) p.val.2 := by
    let z : S := ⟨f n,hF n⟩
    obtain ⟨q,hq⟩ := original_smooth_form_mass_has_compact_core Γ z
    rw [show m (f n)=q.val.1 from hq]
    exact original_compact_form_cross Γ hG x z p q hX hq
  have hL : Tendsto (fun n => inner ℂ (f n).snd (x : V).snd) atTop
      (𝓝 (inner ℂ (y : V).snd (x : V).snd)) :=
    ((WithLp.continuous_snd 2 (CoreL2 M) (CoreGradientL2 Γ)).inner continuous_const).tendsto (y : V) |>.comp hLim
  have hR : Tendsto (fun n => inner ℂ (m (f n)) p.val.2) atTop
      (𝓝 (inner ℂ (m (y : V)) p.val.2)) :=
    ((massOnAmbientForm Γ).continuous.inner continuous_const).tendsto (y : V) |>.comp hLim
  exact tendsto_nhds_unique hL (hR.congr' (Eventually.of_forall fun n => (hPair n).symm))

#print axioms original_compact_core_lifts_to_complete_form

end WP.V5.Stage1.RegularizedHeat.EisensteinConstantTerm
