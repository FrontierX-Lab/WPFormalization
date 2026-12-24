import Papers.WP.Proof.Spectral.CriticalMatching.IsometricTransplant.ActualTrialTransport
import Papers.WP.Proof.Spectral.CriticalMatching.IsometricTransplant.AreaTransport
import Papers.WP.Proof.Spectral.CriticalMatching.MovingArea.FiniteActualIntegrals

/-! Exact graph-limit transport through the physical marking. Neither the
limit state nor its Laplacian companion need compact support. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 0

namespace WP.V5.Stage1.IsometricTransplant

open Set Filter MeasureTheory Function WP.V5.Stage1.LocalTrialTransport
open WP.Geometry.HyperbolicModel WP.V5.Task2.CriticalMoving WP.V5.Stage1.MovingArea
open scoped UpperHalfPlane MatrixGroups _root_.Topology

section L2

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  [MeasurableSpace X] [MeasurableSpace Y] [BorelSpace X] [BorelSpace Y]
  [T2Space X] [T2Space Y] {U : Set X} {V : Set Y}
  (hU : IsOpen U) (hV : IsOpen V) (e : U ≃ₜ V) (μ : Measure X) (ν : Measure Y)
  (hMP : MeasurePreserving e (μ.comap Subtype.val) (ν.comap Subtype.val))

include hU hV hMP in
/-- Zero-extended physical transport is well-defined on arbitrary L² raw
representatives, using the actual restricted area on the two domains. -/
theorem memLp_open_transport (u : X → ℂ) (hu : MemLp u 2 μ) :
    MemLp (transport e (fun x : U => u x.val)) 2 ν := by
  let f := transport e (fun x : U => u x.val)
  have hRes := (hu.mono_measure Measure.restrict_le_self).comp_measurePreserving
    (measurePreserving_subtype_coe (μa := μ) hU.measurableSet)
  have hTrans := hRes.comp_measurePreserving (MeasurePreserving.symm e.toMeasurableEquiv hMP)
  have hf : MemLp f 2 (ν.restrict V) := by
    let s := measurePreserving_subtype_coe (μa := ν) hV.measurableSet
    rw [← s.map_eq]
    apply ((MeasurableEmbedding.subtype_coe hV.measurableSet).memLp_map_measure_iff).mpr
    convert hTrans using 1
    funext y
    exact transport_on e _ y
  have hf0 : V.indicator f = f := by
    funext y
    by_cases h : y ∈ V
    · exact indicator_of_mem h _
    · rw [indicator_of_notMem h]
      exact (transport_off e _ h).symm
  change MemLp f 2 ν
  rw [← hf0]
  exact (memLp_indicator_iff_restrict hV.measurableSet).mpr hf

include hU hV hMP in
private theorem norm_open_transport_sq (u : X → ℂ) (hu : MemLp u 2 μ) :
    let f := transport e (fun x : U => u x.val)
    let hf := memLp_open_transport hU hV e μ ν hMP u hu
    ‖hf.toLp f‖ ^ 2 = ∫ x in U, ‖u x‖ ^ 2 ∂μ := by
  dsimp only
  rw [norm_toLp_sq_eq_integral]
  have hEq : transport e (fun x : U => (U.indicator u) x.val) =
      transport e (fun x : U => u x.val) := by
    exact congrArg (transport e) (funext fun x : U => indicator_of_mem x.property _)
  have hh := integral_zero_extended_transport hU hV e μ ν hMP (U.indicator u)
    (fun x hx => indicator_of_notMem hx _) (fun z => ‖z‖ ^ 2) (by simp)
  rw [hEq] at hh
  rw [hh, ← integral_indicator hU.measurableSet]
  congr 1
  funext x
  by_cases h : x ∈ U <;> simp [h]

include hU hV hMP in
private theorem norm_open_transport_eq (u : X → ℂ) (hu : MemLp u 2 μ)
    (h0 : ∀ x ∉ U, u x = 0) :
    let f := transport e (fun x : U => u x.val)
    ‖(memLp_open_transport hU hV e μ ν hMP u hu).toLp f‖ = ‖hu.toLp u‖ := by
  dsimp only
  have h := norm_open_transport_sq hU hV e μ ν hMP u hu
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by simp [h0 x hx]),
    ← norm_toLp_sq_eq_integral μ u hu] at h
  nlinarith [norm_nonneg ((memLp_open_transport hU hV e μ ν hMP u hu).toLp
    (transport e (fun x : U => u x.val))), norm_nonneg (hu.toLp u)]

include hU hV hMP in
private theorem norm_open_transport_le (u : X → ℂ) (hu : MemLp u 2 μ) :
    let f := transport e (fun x : U => u x.val)
    ‖(memLp_open_transport hU hV e μ ν hMP u hu).toLp f‖ ≤ ‖hu.toLp u‖ := by
  dsimp only
  have h := norm_open_transport_sq hU hV e μ ν hMP u hu
  have hInt := (memLp_two_iff_integrable_sq_norm hu.aestronglyMeasurable).mp hu
  have hSq : ‖(memLp_open_transport hU hV e μ ν hMP u hu).toLp
      (transport e (fun x : U => u x.val))‖ ^ 2 ≤ ‖hu.toLp u‖ ^ 2 := by
    rw [h, norm_toLp_sq_eq_integral]
    exact setIntegral_le_integral hInt (Eventually.of_forall fun _ => sq_nonneg _)
  by_contra! hGt
  exact (not_lt_of_ge hSq) (pow_lt_pow_left₀ hGt (norm_nonneg _) (by decide : 2 ≠ 0))

omit [MeasurableSpace X] [MeasurableSpace Y] [BorelSpace X] [BorelSpace Y] [T2Space X] [T2Space Y] in
private theorem open_transport_sub (u v : X → ℂ) :
    transport e (fun x : U => (u - v) x.val) =
      transport e (fun x : U => u x.val) - transport e (fun x : U => v x.val) := by
  funext y
  by_cases hy : y ∈ V
  · let z : V := ⟨y,hy⟩
    change transport e _ z.val = transport e _ z.val - transport e _ z.val
    simp only [transport_on, Pi.sub_apply]
  · simp only [Pi.sub_apply, transport_off e _ hy, sub_zero]

omit [MeasurableSpace X] [MeasurableSpace Y] [BorelSpace X] [BorelSpace Y] [T2Space X] [T2Space Y] in
private theorem open_transport_smul (c : ℝ) (u : X → ℂ) :
    transport e (fun x : U => (c • u) x.val) = c • transport e (fun x : U => u x.val) := by
  funext y
  by_cases hy : y ∈ V
  · let z : V := ⟨y,hy⟩
    change transport e _ z.val = c • transport e _ z.val
    simp only [transport_on, Pi.smul_apply]
  · simp only [Pi.smul_apply, transport_off e _ hy, smul_zero]

include hU hV hMP in
private theorem tendsto_open_transport (u : ℕ → X → ℂ) (v : X → ℂ)
    (hu : ∀ n, MemLp (u n) 2 μ) (hv : MemLp v 2 μ)
    (h : Tendsto (fun n => (hu n).toLp (u n)) atTop (𝓝 (hv.toLp v))) :
    Tendsto (fun n => (memLp_open_transport hU hV e μ ν hMP (u n) (hu n)).toLp
      (transport e (fun x : U => u n x.val))) atTop
      (𝓝 ((memLp_open_transport hU hV e μ ν hMP v hv).toLp
        (transport e (fun x : U => v x.val)))) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply squeeze_zero (fun _ => norm_nonneg _) _ (tendsto_iff_norm_sub_tendsto_zero.mp h)
  intro n
  have hh := norm_open_transport_le hU hV e μ ν hMP (u n - v) ((hu n).sub hv)
  dsimp only at hh
  rw [MemLp.toLp_sub] at hh
  have hf := (memLp_open_transport hU hV e μ ν hMP (u n) (hu n)).sub
    (memLp_open_transport hU hV e μ ν hMP v hv)
  rw [← MemLp.toLp_sub]
  have he : (memLp_open_transport hU hV e μ ν hMP (u n - v) ((hu n).sub hv)).toLp
      (transport e (fun x : U => (u n - v) x.val)) = hf.toLp
        (transport e (fun x : U => u n x.val) - transport e (fun x : U => v x.val)) :=
    MemLp.toLp_congr _ _ (Eventually.of_forall (congrFun (open_transport_sub e (u n) v)))
  rw [← he]
  exact hh

include hU hV hMP in
private theorem norm_open_transport_eq_of_supported_limit (u : ℕ → X → ℂ) (v : X → ℂ)
    (hu : ∀ n, MemLp (u n) 2 μ) (hv : MemLp v 2 μ)
    (hu0 : ∀ n x, x ∉ U → u n x = 0)
    (h : Tendsto (fun n => (hu n).toLp (u n)) atTop (𝓝 (hv.toLp v))) :
    ‖(memLp_open_transport hU hV e μ ν hMP v hv).toLp (transport e (fun x : U => v x.val))‖ =
      ‖hv.toLp v‖ := by
  have ht := (tendsto_open_transport hU hV e μ ν hMP u v hu hv h).norm
  have hS := h.norm
  apply tendsto_nhds_unique ht
  exact hS.congr' (Eventually.of_forall fun n =>
    (norm_open_transport_eq hU hV e μ ν hMP (u n) (hu n) (hu0 n)).symm)

end L2

/-- Source graph convergence by tests whose whole support stays in the
physical marking gives a genuine transported graph pair on the target.
In particular the limit may retain complete cusps. The original mass and
operator residual are preserved when the raw pair vanishes off the marking. -/
theorem actual_graph_transport_of_supported_core_limit
    (Γ Δ : Subgroup SL(2, ℝ))
    [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
    {U : Set (ActualPDE.Surface Γ)} {V : Set (ActualPDE.Surface Δ)}
    (hU : IsOpen U) (hV : IsOpen V) (e : U ≃ₜ V) (hLocal : LocalMobiusInverse Γ Δ e)
    (hMP : MeasurePreserving e ((OrbitSurface.area Γ).comap Subtype.val)
      ((OrbitSurface.area Δ).comap Subtype.val))
    (u v : ActualPDE.Surface Γ → ℂ) (hu : MemLp u 2 (OrbitSurface.area Γ))
    (hv : MemLp v 2 (OrbitSurface.area Γ))
    (hu0 : ∀ x ∉ U, u x = 0) (hv0 : ∀ x ∉ U, v x = 0)
    (p q : ℕ → ActualPDE.Surface Γ → ℂ)
    (hp : ∀ n, ActualPDE.IsSmoothSquareIntegrable Γ (p n))
    (hq : ∀ n, MemLp (q n) 2 (OrbitSurface.area Γ))
    (hc : ∀ n, HasCompactSupport (p n)) (hs : ∀ n, tsupport (p n) ⊆ U)
    (hD : ∀ n z, ActualPDE.positiveHyperbolicExpression Γ (p n) z =
      q n (OrbitSurface.projection Γ z))
    (hpu : Tendsto (fun n => (hp n).2.toLp (p n)) atTop (𝓝 (hu.toLp u)))
    (hqv : Tendsto (fun n => (hq n).toLp (q n)) atTop (𝓝 (hv.toLp v))) :
    let f := transport e (fun x : U => u x.val)
    let d := transport e (fun x : U => v x.val)
    ∃ (hf : MemLp f 2 (OrbitSurface.area Δ)) (hd : MemLp d 2 (OrbitSurface.area Δ)),
      (hf.toLp f, hd.toLp d) ∈ ActualOperator.closedDifferentialGraph Δ ∧
      ‖hf.toLp f‖ = ‖hu.toLp u‖ ∧
      ∀ β : ℝ, ‖hd.toLp d - β • hf.toLp f‖ = ‖hv.toLp v - β • hu.toLp u‖ := by
  dsimp only
  let μ := OrbitSurface.area Γ
  let ν := OrbitSurface.area Δ
  let f := transport e (fun x : U => u x.val)
  let d := transport e (fun x : U => v x.val)
  let hf := memLp_open_transport hU hV e μ ν hMP u hu
  let hd := memLp_open_transport hU hV e μ ν hMP v hv
  refine ⟨hf, hd, ?_, norm_open_transport_eq hU hV e μ ν hMP u hu hu0, ?_⟩
  · have hP := tendsto_open_transport hU hV e μ ν hMP p u (fun n => (hp n).2) hu hpu
    have hQ := tendsto_open_transport hU hV e μ ν hMP q v hq hv hqv
    apply (ActualOperator.compactCoreGraph Δ).isClosed_topologicalClosure.mem_of_tendsto
      (hP.prodMk_nhds hQ)
    refine Eventually.of_forall fun n => ?_
    obtain ⟨_,_,_,_,hGraph,_⟩ :=
      actual_isometric_raw_transport Γ Δ hV e hLocal (p n) (q n) (hp n) (hc n) (hs n) (hD n)
    exact hGraph
  · intro β
    have hvu := hv.sub (hu.const_smul β)
    have h := norm_open_transport_eq hU hV e μ ν hMP (v - β • u) hvu (fun x hx => by
      simp only [Pi.sub_apply,Pi.smul_apply,hu0 x hx,hv0 x hx,smul_zero,sub_zero])
    dsimp only at h
    rw [MemLp.toLp_sub hv (hu.const_smul β), MemLp.toLp_const_smul β hu] at h
    rw [← MemLp.toLp_const_smul β hf, ← MemLp.toLp_sub hd (hf.const_smul β)]
    have hEq : transport e (fun x : U => (v - β • u) x.val) = d - β • f := by
      rw [open_transport_sub, open_transport_smul]
    have he := MemLp.toLp_congr
      (memLp_open_transport hU hV e μ ν hMP (v - β • u) hvu) (hd.sub (hf.const_smul β))
      (Eventually.of_forall (congrFun hEq))
    rwa [he] at h

/-- A localized graph approximation itself supplies exact norm
preservation at the noncompact limit. Raw representatives need no
separate pointwise support assumptions. -/
theorem actual_graph_transport_of_supported_limit
    (Γ Δ : Subgroup SL(2, ℝ))
    [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
    {U : Set (ActualPDE.Surface Γ)} {V : Set (ActualPDE.Surface Δ)}
    (hU : IsOpen U) (hV : IsOpen V) (e : U ≃ₜ V) (hLocal : LocalMobiusInverse Γ Δ e)
    (hMP : MeasurePreserving e ((OrbitSurface.area Γ).comap Subtype.val)
      ((OrbitSurface.area Δ).comap Subtype.val))
    (u v : ActualPDE.Surface Γ → ℂ) (hu : MemLp u 2 (OrbitSurface.area Γ))
    (hv : MemLp v 2 (OrbitSurface.area Γ))
    (p q : ℕ → ActualPDE.Surface Γ → ℂ)
    (hp : ∀ n, ActualPDE.IsSmoothSquareIntegrable Γ (p n))
    (hq : ∀ n, MemLp (q n) 2 (OrbitSurface.area Γ))
    (hc : ∀ n, HasCompactSupport (p n)) (hs : ∀ n, tsupport (p n) ⊆ U)
    (hD : ∀ n z, ActualPDE.positiveHyperbolicExpression Γ (p n) z =
      q n (OrbitSurface.projection Γ z))
    (hpu : Tendsto (fun n => (hp n).2.toLp (p n)) atTop (𝓝 (hu.toLp u)))
    (hqv : Tendsto (fun n => (hq n).toLp (q n)) atTop (𝓝 (hv.toLp v))) :
    let f := transport e (fun x : U => u x.val)
    let d := transport e (fun x : U => v x.val)
    ∃ (hf : MemLp f 2 (OrbitSurface.area Δ)) (hd : MemLp d 2 (OrbitSurface.area Δ)),
      (hf.toLp f, hd.toLp d) ∈ ActualOperator.closedDifferentialGraph Δ ∧
      ‖hf.toLp f‖ = ‖hu.toLp u‖ ∧
      ∀ β : ℝ, ‖hd.toLp d - β • hf.toLp f‖ = ‖hv.toLp v - β • hu.toLp u‖ := by
  dsimp only
  let μ := OrbitSurface.area Γ
  let ν := OrbitSurface.area Δ
  let f := transport e (fun x : U => u x.val)
  let d := transport e (fun x : U => v x.val)
  let hf := memLp_open_transport hU hV e μ ν hMP u hu
  let hd := memLp_open_transport hU hV e μ ν hMP v hv
  have hp0 (n : ℕ) (x : ActualPDE.Surface Γ) (hx : x ∉ U) : p n x = 0 := by
    by_contra h
    exact hx (hs n (subset_tsupport (p n) h))
  have hq0 (n : ℕ) (x : ActualPDE.Surface Γ) (hx : x ∉ U) : q n x = 0 := by
    obtain ⟨z,rfl⟩ := OrbitSurface.projection_surjective Γ x
    rw [← hD n z]
    exact WP.V5.Stage1.MarkedQuotientTransport.positive_expression_off_support Γ (p n) z
      (fun h => hx (hs n h))
  refine ⟨hf, hd, ?_, norm_open_transport_eq_of_supported_limit hU hV e μ ν hMP p u
    (fun n => (hp n).2) hu hp0 hpu, ?_⟩
  · have hP := tendsto_open_transport hU hV e μ ν hMP p u (fun n => (hp n).2) hu hpu
    have hQ := tendsto_open_transport hU hV e μ ν hMP q v hq hv hqv
    apply (ActualOperator.compactCoreGraph Δ).isClosed_topologicalClosure.mem_of_tendsto
      (hP.prodMk_nhds hQ)
    refine Eventually.of_forall fun n => ?_
    obtain ⟨_,_,_,_,hGraph,_⟩ :=
      actual_isometric_raw_transport Γ Δ hV e hLocal (p n) (q n) (hp n) (hc n) (hs n) (hD n)
    exact hGraph
  · intro β
    have hvu := hv.sub (hu.const_smul β)
    let s (n : ℕ) := q n - β • p n
    have hsL (n : ℕ) : MemLp (s n) 2 μ := (hq n).sub ((hp n).2.const_smul β)
    have hs0 (n : ℕ) (x : ActualPDE.Surface Γ) (hx : x ∉ U) : s n x = 0 := by
      simp only [s,Pi.sub_apply,Pi.smul_apply,hp0 n x hx,hq0 n x hx,smul_zero,sub_zero]
    have hSeq (n : ℕ) : (hsL n).toLp (s n) = (hq n).toLp (q n) - β • (hp n).2.toLp (p n) := by
      dsimp only [s]
      rw [MemLp.toLp_sub (hq n) ((hp n).2.const_smul β), MemLp.toLp_const_smul β (hp n).2]
    have hsT : Tendsto (fun n => (hsL n).toLp (s n)) atTop (𝓝 (hvu.toLp (v - β • u))) := by
      rw [show (fun n => (hsL n).toLp (s n)) = _ from funext hSeq,
        MemLp.toLp_sub hv (hu.const_smul β), MemLp.toLp_const_smul β hu]
      exact hqv.sub (hpu.const_smul β)
    have h := norm_open_transport_eq_of_supported_limit hU hV e μ ν hMP s (v - β • u)
      hsL hvu hs0 hsT
    rw [MemLp.toLp_sub hv (hu.const_smul β), MemLp.toLp_const_smul β hu] at h
    rw [← MemLp.toLp_const_smul β hf, ← MemLp.toLp_sub hd (hf.const_smul β)]
    have hEq : transport e (fun x : U => (v - β • u) x.val) = d - β • f := by
      rw [open_transport_sub, open_transport_smul]
    have he := MemLp.toLp_congr
      (memLp_open_transport hU hV e μ ν hMP (v - β • u) hvu) (hd.sub (hf.const_smul β))
      (Eventually.of_forall (congrFun hEq))
    rwa [he] at h

end WP.V5.Stage1.IsometricTransplant
