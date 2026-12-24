import Papers.WP.Proof.Spectral.ActualLaplacian.ContinuousGraphRepresentative
import Papers.WP.Proof.Spectral.V5LaplacianClassicalBridges
import Papers.WP.Proof.Spectral.ActualLaplacian.LocalRellich.QuotientL2Restriction
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
import Mathlib.Analysis.Normed.Operator.Banach

/-! Evaluation of the continuous representative is a bounded linear
functional on the original closed graph, with the actual quotient area. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

open Set Filter MeasureTheory
open scoped Topology MatrixGroups UpperHalfPlane BoundedContinuousFunction ENNReal

namespace WP.V5.Task2.CriticalMoving.ActualOperator

open WP.Geometry.HyperbolicModel PartialSpectral

variable (Γ : Subgroup SL(2,ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

private theorem original_open_subtype_measure_positive {U : Set (ActualPDE.Surface Γ)} (hU : IsOpen U) :
    ((ActualPDE.surfaceArea Γ).comap ((↑) : U → ActualPDE.Surface Γ)).IsOpenPosMeasure := by
  let μ := ActualPDE.surfaceArea Γ
  let ν := μ.comap ((↑) : U → ActualPDE.Surface Γ)
  have hMP : MeasurePreserving ((↑) : U → ActualPDE.Surface Γ) ν (μ.restrict U) :=
    measurePreserving_subtype_coe hU.measurableSet
  refine ⟨fun V hV hVN => ?_⟩
  let E := ((↑) : U → ActualPDE.Surface Γ) '' V
  have hE : IsOpen E := hU.isOpenEmbedding_subtypeVal.isOpenMap _ hV
  have hES : E ⊆ U := by rintro _ ⟨x,_,rfl⟩; exact x.property
  have hM : ν V = μ E := by
    have h := congrArg (fun m : Measure (ActualPDE.Surface Γ) => m E) hMP.map_eq
    rw [Measure.map_apply hMP.measurable hE.measurableSet,Measure.restrict_apply hE.measurableSet,
      inter_eq_left.mpr hES] at h
    have hInv : ((↑) : U → ActualPDE.Surface Γ) ⁻¹' E = V := Set.preimage_image_eq _ Subtype.val_injective
    rwa [hInv] at h
  rw [hM]
  exact hE.measure_ne_zero μ (hVN.image _)

/-- Restriction of the original graph representative to a relatively compact open set
is bounded in the uniform norm. -/
theorem exists_actual_graph_bounded_restriction
    (hG : GraphSingleValued (closedDifferentialGraph Γ)) (hArea : ActualPDE.surfaceArea Γ univ ≠ ⊤)
    {U : Set (ActualPDE.Surface Γ)} (hU : IsOpen U) (hUC : IsCompact (closure U)) :
    ∃ L : (laplacian Γ hG).graph →L[ℂ] (U →ᵇ ℂ),
      ∀ x : (laplacian Γ hG).graph, ∀ (u : ActualPDE.Surface Γ → ℂ), Continuous u →
        u =ᵐ[ActualPDE.surfaceArea Γ] ((x.val.1 : H Γ) : ActualPDE.Surface Γ → ℂ) →
          ∀ p : U, L x p = u p.val := by
  classical
  let Q := ActualPDE.Surface Γ
  let μ := ActualPDE.surfaceArea Γ
  let A := laplacian Γ hG
  let G := A.graph
  have hClosed : IsClosed (G : Set (H Γ × H Γ)) := laplacian_isClosed Γ hG
  have : CompleteSpace G := hClosed.isComplete.completeSpace_coe
  have hAdj : G = (compactCoreGraph Γ).adjoint := by
    let h0 := compactCoreGraph_singleValued Γ
    let T := minimalLaplacian Γ h0
    have hTA : A = T.adjoint := laplacian_eq_maximal Γ h0 hG
    have hTg : T.graph = compactCoreGraph Γ := operatorFromGraph_graph _ h0
    have hTd : Dense (T.domain : Set (H Γ)) := compactCoreGraph_dense Γ
    change A.graph = _
    rw [hTA,LinearPMap.adjoint_graph_eq_graph_adjoint hTd,hTg]
  have hRep (x : G) := actual_adjoint_pair_has_continuous_representative Γ x.val.1 x.val.2
    (show x.val ∈ (compactCoreGraph Γ).adjoint from hAdj ▸ x.property)
  choose u hu huAe using hRep
  let ν := μ.comap ((↑) : U → Q)
  have hMP : MeasurePreserving ((↑) : U → Q) ν (μ.restrict U) := measurePreserving_subtype_coe hU.measurableSet
  have : IsFiniteMeasure μ := ⟨hArea.lt_top⟩
  have : IsFiniteMeasure ν := by
    have he := congrArg (fun m : Measure Q => m univ) hMP.map_eq
    rw [Measure.map_apply hMP.measurable MeasurableSet.univ,preimage_univ,Measure.restrict_apply_univ] at he
    constructor
    rw [he]
    exact measure_lt_top μ U
  have : ν.IsOpenPosMeasure := original_open_subtype_measure_positive Γ hU
  have hBound (x : G) : ∃ B : ℝ, ∀ y : U, ‖u x y.val‖ ≤ B := by
    obtain ⟨B,hB⟩ := (hUC.image (hu x).norm).bddAbove
    exact ⟨B,fun y => hB (mem_image_of_mem (fun q => ‖u x q‖) (subset_closure y.property))⟩
  let F (x : G) : U →ᵇ ℂ := BoundedContinuousFunction.mkOfBound
    ⟨fun q => u x q.val,(hu x).comp continuous_subtype_val⟩
    ((hBound x).choose+(hBound x).choose) (by
      intro q r
      change dist (u x q.val) (u x r.val) ≤ _
      rw [dist_eq_norm]
      exact (norm_sub_le _ _).trans (add_le_add ((hBound x).choose_spec q) ((hBound x).choose_spec r)))
  let T : G →ₗ[ℂ] (U →ᵇ ℂ) :=
    { toFun := F
      map_add' := by
        intro x y
        have hAe : u (x+y) =ᵐ[μ] u x+u y := by
          filter_upwards [huAe (x+y),huAe x,huAe y,Lp.coeFn_add x.val.1 y.val.1] with z h₀ hx hy hadd
          change u (x+y) z = (x.val.1+y.val.1) z at h₀
          change (x.val.1+y.val.1) z = x.val.1 z+y.val.1 z at hadd
          exact h₀.trans (hadd.trans (congrArg₂ (·+·) hx.symm hy.symm))
        have hSum : u (x+y) = u x+u y := Measure.eq_of_ae_eq hAe (hu (x+y)) ((hu x).add (hu y))
        ext q
        exact congrFun hSum q.val
      map_smul' := by
        intro c x
        have hAe : u (c • x) =ᵐ[μ] c • u x := by
          filter_upwards [huAe (c • x),huAe x,Lp.coeFn_smul c x.val.1] with z h₀ hx hs
          change u (c • x) z = (c • x.val.1) z at h₀
          change (c • x.val.1) z = c • x.val.1 z at hs
          exact h₀.trans (hs.trans (congrArg (c • ·) hx.symm))
        have hScalar : u (c • x) = c • u x := Measure.eq_of_ae_eq hAe (hu (c • x)) ((hu x).const_smul c)
        ext q
        exact congrFun hScalar q.val }
  let P₀ := quotientL2Restrict Γ U
  let P₁ := (Lp.compMeasurePreservingₗᵢ ℝ ((↑) : U → Q) hMP (E := ℂ) (p := 2)).toContinuousLinearMap
  let P (x : G) : Lp ℂ 2 ν := P₁ (P₀ x.val.1)
  have hP : Continuous P := P₁.continuous.comp (P₀.continuous.comp (continuous_fst.comp continuous_subtype_val))
  let J := BoundedContinuousFunction.toLp (E := ℂ) 2 ν ℂ
  have hJ : Function.Injective J := BoundedContinuousFunction.toLp_injective ν
  have hB (x : G) : J (T x) = P x := by
    apply Lp.ext
    have hJx := BoundedContinuousFunction.coeFn_toLp (𝕜 := ℂ) 2 ν (T x)
    have hPx := Lp.coeFn_compMeasurePreserving (P₀ x.val.1) hMP
    have hRestr : (P₀ x.val.1 : Q → ℂ) =ᵐ[μ.restrict U] (x.val.1 : Q → ℂ) :=
      ((Lp.memLp x.val.1).mono_measure Measure.restrict_le_self).coeFn_toLp
    have hPx' := hMP.quasiMeasurePreserving.ae_eq_comp hRestr
    have hUx := hMP.quasiMeasurePreserving.ae_eq_comp (ae_restrict_of_ae (huAe x))
    exact hJx.trans (hUx.trans (hPx.trans hPx').symm)
  have hTC : IsClosed (T.graph : Set (G × (U →ᵇ ℂ))) := by
    have hEq : (T.graph : Set (G × (U →ᵇ ℂ))) = {q | J q.2 = P q.1} := by
      ext q
      change q.2 = T q.1 ↔ J q.2 = P q.1
      rw [←hB]
      exact ⟨congrArg J,fun h => hJ h⟩
    rw [hEq]
    exact isClosed_eq (J.continuous.comp continuous_snd) (hP.comp continuous_fst)
  let T' := ContinuousLinearMap.ofIsClosedGraph hTC
  refine ⟨T', fun x w hC hw p => ?_⟩
  have hEq : u x = w := Measure.eq_of_ae_eq ((huAe x).trans hw.symm) (hu x) hC
  change u x p.val = w p.val
  exact congrFun hEq p.val

/-- At each actual quotient point, point evaluation extends to a bounded
linear functional on the graph of the original closed Laplacian. -/
theorem exists_actual_graph_point_evaluation
    (hG : GraphSingleValued (closedDifferentialGraph Γ)) (hArea : ActualPDE.surfaceArea Γ univ ≠ ⊤)
    (p : ActualPDE.Surface Γ) :
    ∃ L : (laplacian Γ hG).graph →L[ℂ] ℂ,
      ∀ x : (laplacian Γ hG).graph, ∀ (u : ActualPDE.Surface Γ → ℂ), Continuous u →
        u =ᵐ[ActualPDE.surfaceArea Γ] ((x.val.1 : H Γ) : ActualPDE.Surface Γ → ℂ) → L x = u p := by
  obtain ⟨U, hU, hp, hK⟩ := exists_isOpen_mem_isCompact_closure p
  obtain ⟨L, hL⟩ := exists_actual_graph_bounded_restriction Γ hG hArea hU hK
  exact ⟨(BoundedContinuousFunction.evalCLM ℂ (⟨p, hp⟩ : U)).comp L,
    fun x u hu ha => hL x u hu ha ⟨p, hp⟩⟩

/-- The actual Laplacian graph restricts boundedly to a parametrized compact set. -/
theorem exists_actual_graph_compact_pullback
    (hG : GraphSingleValued (closedDifferentialGraph Γ)) (hArea : ActualPDE.surfaceArea Γ univ ≠ ⊤)
    {K : Type*} [TopologicalSpace K] [CompactSpace K] {γ : K → ActualPDE.Surface Γ}
    (hγ : Continuous γ) :
    ∃ L : (laplacian Γ hG).graph →L[ℂ] (K →ᵇ ℂ),
      ∀ x : (laplacian Γ hG).graph, ∀ (u : ActualPDE.Surface Γ → ℂ), Continuous u →
        u =ᵐ[ActualPDE.surfaceArea Γ] ((x.val.1 : H Γ) : ActualPDE.Surface Γ → ℂ) →
          ∀ p : K, L x p = u (γ p) := by
  obtain ⟨U, hU, hRange, hK⟩ := exists_isOpen_superset_and_isCompact_closure
    (isCompact_range hγ)
  obtain ⟨L, hL⟩ := exists_actual_graph_bounded_restriction Γ hG hArea hU hK
  let F : C(K, U) := ⟨fun p => ⟨γ p, hRange (mem_range_self p)⟩, hγ.subtype_mk _⟩
  refine ⟨(BoundedContinuousFunction.compContinuousCLM ℂ ℂ F).comp L, ?_⟩
  intro x u hu ha p
  simpa only [ContinuousLinearMap.comp_apply, BoundedContinuousFunction.compContinuousCLM_apply,
    BoundedContinuousFunction.compContinuous_apply, F, ContinuousMap.coe_mk, Subtype.coe_mk] using hL x u hu ha (F p)

#print axioms exists_actual_graph_bounded_restriction
#print axioms exists_actual_graph_point_evaluation
#print axioms exists_actual_graph_compact_pullback

end WP.V5.Task2.CriticalMoving.ActualOperator
