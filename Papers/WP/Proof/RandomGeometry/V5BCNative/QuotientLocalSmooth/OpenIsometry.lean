import Papers.WP.Proof.RandomGeometry.V5BCNative.QuotientLocalSmooth.MetricCharts
import Papers.WP.Proof.RandomGeometry.V5BCNative.QuotientLocalSmooth.Classical

/-! OWN local lifting of an actual quotient open isometry into two actual
metric/analytic upper-half-plane charts. The one classical upper-half-plane
theorem is used only upstairs. No quotient smoothness/PSL/holonomy result is
an added premise or Source field. -/
noncomputable section
set_option maxHeartbeats 2000000
open Set Metric Filter Topology
open scoped UpperHalfPlane MatrixGroups Manifold ContDiff
namespace WP.V5.Brownian.BC.QuotientLocalSmooth
open WP.Geometry.HyperbolicModel

lemma poincare_partial_smooth (P : OpenPartialHomeomorph ℍ ℍ)
    (hP : Isometry (fun x : P.source => P x.val)) :
    ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ P P.source := by
  let e : P.source ≃ᵢ P.target :=
    { toEquiv := P.toHomeomorphSourceTarget.toEquiv
      isometry_toFun := hP }
  have h := (Classical.published_local_poincare_smooth P.source P.target
    P.open_source P.open_target e).1
  apply h.congr
  intro z hz
  simp only [LocalSmoothProposal.extendOpenIsometry,dite_eq_left hz]
  rfl

lemma quotient_partial_isometry_smooth
    (Γ Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
    (f : OpenPartialHomeomorph (OrbitSurface Γ) (OrbitSurface Δ))
    (hf : Isometry (fun x : f.source => f x.val)) :
    ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ f f.source := by
  intro p hp
  obtain ⟨E,hpE,hEi,hEa,hEa'⟩ := exists_metric_chart Γ p
  obtain ⟨F,hpF,hFi,_hFa,hFa'⟩ := exists_metric_chart Δ (f p)
  let P := (E.symm.trans f).trans F
  have hq : E p∈P.source := by
    refine ⟨⟨E.map_source hpE,?_⟩,?_⟩
    · change E.symm (E p)∈f.source
      rw [E.left_inv hpE]
      exact hp
    · change f (E.symm (E p))∈F.source
      rw [E.left_inv hpE]
      exact hpF
  have hPi : Isometry (fun x : P.source => P x.val) := by
    apply Isometry.of_dist_eq
    intro x y
    have hx : E.symm x.val∈E.source := E.symm.map_source x.property.1.1
    have hy : E.symm y.val∈E.source := E.symm.map_source y.property.1.1
    have hF := hFi.dist_eq ⟨f (E.symm x.val),x.property.2⟩ ⟨f (E.symm y.val),y.property.2⟩
    have hQ := hf.dist_eq ⟨E.symm x.val,x.property.1.2⟩ ⟨E.symm y.val,y.property.1.2⟩
    have hE := hEi.dist_eq ⟨E.symm x.val,hx⟩ ⟨E.symm y.val,hy⟩
    have hxE := E.right_inv x.property.1.1
    have hyE := E.right_inv y.property.1.1
    change dist (F (f (E.symm x.val))) (F (f (E.symm y.val)))=dist x.val y.val
    calc
      _ = dist (f (E.symm x.val)) (f (E.symm y.val)) := hF
      _ = dist (E.symm x.val) (E.symm y.val) := hQ
      _ = dist x.val y.val := by simpa only [hxE,hyE,Subtype.dist_eq] using hE.symm
  have hPs := (poincare_partial_smooth P hPi (E p) hq).contMDiffAt (P.open_source.mem_nhds hq)
  have hEs := (hEa p hpE).of_le (show (∞ : ℕ∞ω)≤ω from le_top)
  have hFs := (hFa' (P (E p))).of_le (show (∞ : ℕ∞ω)≤ω from le_top)
  have hh := hFs.comp p (hPs.comp p hEs)
  have hW : p∈E.source ∩ (f.source ∩ f ⁻¹' F.source) := ⟨hpE,hp,hpF⟩
  have hWo : IsOpen (E.source ∩ (f.source ∩ f ⁻¹' F.source)) :=
    E.open_source.inter (f.isOpen_inter_preimage F.open_source)
  apply (hh.congr_of_eventuallyEq ?_).contMDiffWithinAt
  filter_upwards [hWo.mem_nhds hW] with z hz
  change f z=F.symm (F (f (E.symm (E z))))
  rw [E.left_inv hz.1,F.left_inv hz.2.2]

end WP.V5.Brownian.BC.QuotientLocalSmooth
