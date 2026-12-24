import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicRegularLeafCompleteFlow

/-! Uniform local lifetimes for the actual ambient manifold vector field. -/

noncomputable section
set_option autoImplicit false
open Set Function Filter Metric Topology
open scoped Manifold ContDiff NNReal

namespace WP.Spectral.RelativeGeodesic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold I 1 M]
  [BoundarylessManifold I M]

set_option backward.isDefEq.respectTransparency false in
/-- The C¹ ambient vector field has one local time interval for all
initial points in an open neighbourhood of the chosen point. -/
theorem exists_uniform_manifold_local_integral_curves
    (v : (x : M) → TangentSpace I x) (x₀ : M)
    (hv : CMDiffAt 1 (fun x => (⟨x,v x⟩ : TangentBundle I M)) x₀) :
    ∃ U : Set M, IsOpen U ∧ x₀ ∈ U ∧
      ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ U, ∃ γ : ℝ → M, γ 0 = x ∧ IsMIntegralCurveOn γ v (Ioo (-δ) δ) := by
  let e := extChartAt I x₀
  let p := e x₀
  let f (z : E) : E := tangentCoordChange I (e.symm z) x₀ (e.symm z) (v (e.symm z))
  have hx : I.IsInteriorPoint x₀ := BoundarylessManifold.isInteriorPoint
  have hp : p ∈ interior e.target := (I.isInteriorPoint_iff.mp hx)
  rw [contMDiffAt_iff] at hv
  obtain ⟨_,hv⟩ := hv
  have hf : ContDiffAt ℝ 1 f p := (hv.contDiffAt (range_mem_nhds_isInteriorPoint hx)).snd
  obtain ⟨ε,hε,a,r,L,K,hr,hPic⟩ := IsPicardLindelof.of_contDiffAt_one hf
  obtain ⟨α,hα,hC⟩ := (hPic 0).exists_forall_mem_closedBall_eq_hasDerivWithinAt_continuousOn
  let P := closedBall p (r : ℝ) ×ˢ Icc (0 - ε) (0 + ε)
  have hPR : (0 : ℝ) < r := by exact_mod_cast hr
  have hP : P ∈ 𝓝 (p,(0 : ℝ)) := by
    rw [nhds_prod_eq]
    exact Filter.prod_mem_prod (closedBall_mem_nhds p hPR) (Icc_mem_nhds (by linarith) (by linarith))
  have hαC := (hC (p,0) (mem_of_mem_nhds hP)).continuousAt hP
  have hαp : α (p,0) = p := (hα p (mem_closedBall_self hPR.le)).1
  have hNear : α ⁻¹' interior e.target ∈ 𝓝 (p,(0 : ℝ)) := hαC
    (isOpen_interior.mem_nhds (hαp.symm ▸ hp))
  obtain ⟨δ,hδ,hδP⟩ := Metric.mem_nhds_iff.mp (inter_mem hP hNear)
  let U := e.source ∩ e ⁻¹' ball p δ
  have heS : IsOpen e.source := isOpen_extChartAt_source _
  have he₀ : x₀ ∈ e.source := mem_extChartAt_source x₀
  have hU : IsOpen U := (continuousOn_extChartAt x₀).isOpen_inter_preimage heS isOpen_ball
  have hxU : x₀ ∈ U := ⟨he₀,mem_ball_self hδ⟩
  refine ⟨U,hU,hxU,δ,hδ,?_⟩
  intro y hy
  let g (t : ℝ) := α (e y,t)
  have hDom (t : ℝ) (ht : t ∈ Ioo (-δ) δ) : (e y,t) ∈ P ∩ α ⁻¹' interior e.target := by
    apply hδP
    rw [mem_ball,Prod.dist_eq,max_lt_iff]
    refine ⟨hy.2,?_⟩
    rw [Real.dist_eq,sub_zero,abs_lt]
    exact ht
  have h0 : g 0 = e y := (hα (e y) (hDom 0 ⟨by linarith,hδ⟩).1.1).1
  let γ := e.symm ∘ g
  have hγ₀ : γ 0 = y := by
    change e.symm (g 0) = y
    rw [h0,e.left_inv hy.1]
  refine ⟨γ,hγ₀,?_⟩
  intro t ht
  have hmem : g t ∈ interior e.target := (hDom t ht).2
  have hγE : γ t ∈ e.source := e.map_target (interior_subset hmem)
  have hγLocal := mem_extChartAt_source (I := I) (γ t)
  have hεT : t ∈ Ioo (0 - ε) (0 + ε) := by
    have hn : Ioo (-δ) δ ∈ 𝓝 t := isOpen_Ioo.mem_nhds ht
    have hsub : Ioo (-δ) δ ⊆ Icc (0 - ε) (0 + ε) := fun s hs => (hDom s hs).1.2
    have H := mem_of_superset hn hsub
    have hI : t ∈ interior (Icc (0 - ε) (0 + ε)) := mem_interior_iff_mem_nhds.mpr H
    rwa [interior_Icc] at hI
  have hd : HasDerivAt g (f (g t)) t :=
    ((hα (e y) (hDom t ht).1.1).2 t (Ioo_subset_Icc_self hεT)).hasDerivAt (Icc_mem_nhds hεT.1 hεT.2)
  have hvEq : f (g t) = tangentCoordChange I (γ t) x₀ (γ t) (v (γ t)) := rfl
  rw [hvEq, tangentCoordChange_def] at hd
  apply HasMFDerivAt.hasMFDerivWithinAt
  refine ⟨(continuousAt_extChartAt_symm'' (interior_subset hmem)).comp hd.continuousAt,
    HasDerivWithinAt.hasFDerivWithinAt ?_⟩
  simp only [mfld_simps,hasDerivWithinAt_univ]
  change HasDerivAt ((extChartAt I (γ t) ∘ e.symm) ∘ g) (v (γ t)) t
  rw [← tangentCoordChange_self (I := I) (x := γ t) (z := γ t) (v := v (γ t)) hγLocal,
    ← tangentCoordChange_comp (x := x₀) ⟨⟨hγLocal,hγE⟩,hγLocal⟩]
  apply HasFDerivAt.comp_hasDerivAt _ _ hd
  apply HasFDerivWithinAt.hasFDerivAt (s := range I) _ <|
    mem_nhds_iff.mpr ⟨interior e.target,
      subset_trans interior_subset (extChartAt_target_subset_range ..),isOpen_interior,hmem⟩
  rw [← e.right_inv (interior_subset hmem)]
  exact hasFDerivWithinAt_tangentCoordChange ⟨hγE,hγLocal⟩

/-- A compactly supported C¹ ambient field integrates to a complete
real time action. -/
theorem exists_addAction_of_compact_supported_manifold_field
    (v : (x : M) → TangentSpace I x)
    (hv : CMDiff 1 (fun x => (⟨x,v x⟩ : TangentBundle I M)))
    (K : Set M) (hK : IsCompact K) (hZero : ∀ x ∉ K, v x = 0) :
    ∃ A : AddAction ℝ M, ∀ x : M, IsMIntegralCurve (fun t : ℝ => A.vadd t x) v :=
  exists_addAction_of_compact_supported_uniform_local_field v hv K hK hZero
    (fun x _ => exists_uniform_manifold_local_integral_curves v x hv.contMDiffAt)

end WP.Spectral.RelativeGeodesic
