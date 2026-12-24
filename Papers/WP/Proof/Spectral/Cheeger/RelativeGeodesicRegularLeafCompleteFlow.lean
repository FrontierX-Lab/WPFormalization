import Mathlib.Geometry.Manifold.IntegralCurve.UniformTime
import Mathlib.Topology.Compactness.Compact

/-! Complete ambient trajectories from locally uniform existence on a
compact support. -/

noncomputable section
set_option autoImplicit false
open Set Function Filter Metric Topology
open scoped Manifold

namespace WP.Spectral.RelativeGeodesic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold I 1 M]
  [BoundarylessManifold I M]

/-- A smoothly varying vector field has a well-defined additive time
flow whenever it has global integral curves. -/
theorem exists_addAction_of_global_integral_curves (v : (x : M) → TangentSpace I x)
    (hv : CMDiff 1 (fun x => (⟨x,v x⟩ : TangentBundle I M)))
    (hExist : ∀ x : M, ∃ γ : ℝ → M, γ 0 = x ∧ IsMIntegralCurve γ v) :
    ∃ A : AddAction ℝ M, ∀ x : M, IsMIntegralCurve (fun t : ℝ => A.vadd t x) v := by
  classical
  choose γ hγ₀ hγ using hExist
  let A : AddAction ℝ M := {
    vadd := fun t x => γ x t
    zero_vadd := hγ₀
    add_vadd := fun a b x => by
      have h₁ : IsMIntegralCurve (γ x ∘ (fun t => t + b)) v := isMIntegralCurve_comp_add.mpr (hγ x)
      have h₂ := hγ (γ x b)
      have hq : (γ x ∘ (fun t => t + b)) 0 = γ (γ x b) 0 := by simp [hγ₀]
      exact congrFun (isMIntegralCurve_Ioo_eq_of_contMDiff_boundaryless hv h₁ h₂ hq) a }
  exact ⟨A,hγ⟩

/-- On a compact set of starting points, locally uniform integral-curve
lifetimes admit one positive common lower bound. -/
theorem exists_uniform_integral_curves_of_locally_uniform_compact
    (v : (x : M) → TangentSpace I x) (K : Set M) (hK : IsCompact K)
    (hV : ∀ x ∈ K, ∃ U : Set M, IsOpen U ∧ x ∈ U ∧
      ∃ ε : ℝ, 0 < ε ∧ ∀ y ∈ U, ∃ γ : ℝ → M, γ 0 = y ∧ IsMIntegralCurveOn γ v (Ioo (-ε) ε)) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ x ∈ K, ∃ γ : ℝ → M, γ 0 = x ∧ IsMIntegralCurveOn γ v (Ioo (-ε) ε) := by
  classical
  have hV' (x : K) := hV x.val x.property
  choose U hU hx ε hε hLocal using hV'
  have hCover : K ⊆ ⋃ x : K, U x := fun x h => mem_iUnion.mpr ⟨⟨x,h⟩,hx ⟨x,h⟩⟩
  obtain ⟨F,hF⟩ := hK.elim_finite_subcover U hU hCover
  let S := insert (1 : ℝ) (F.image ε)
  have hS : S.Nonempty := ⟨1,Finset.mem_insert_self _ _⟩
  let δ := S.min' hS
  have hδ : 0 < δ := by
    have hm := S.min'_mem hS
    change 0 < S.min' hS
    rcases Finset.mem_insert.mp hm with h | h
    · rw [h]
      norm_num
    · obtain ⟨x,_,he⟩ := Finset.mem_image.mp h
      rw [← he]
      exact hε x
  refine ⟨δ,hδ,?_⟩
  intro x h
  obtain ⟨i,hi,hI⟩ := mem_iUnion₂.mp (hF h)
  have hδi : δ ≤ ε i := Finset.min'_le _ _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem ε hi))
  obtain ⟨γ,hγ₀,hγ⟩ := hLocal i x hI
  exact ⟨γ,hγ₀,hγ.mono (Ioo_subset_Ioo (neg_le_neg hδi) hδi)⟩

/-- The compactly supported original vector field has complete
trajectories as soon as its local lifetime is uniform near each point. -/
theorem exists_addAction_of_compact_supported_uniform_local_field
    (v : (x : M) → TangentSpace I x)
    (hv : CMDiff 1 (fun x => (⟨x,v x⟩ : TangentBundle I M)))
    (K : Set M) (hK : IsCompact K) (hZero : ∀ x ∉ K, v x = 0)
    (hV : ∀ x ∈ K, ∃ U : Set M, IsOpen U ∧ x ∈ U ∧
      ∃ ε : ℝ, 0 < ε ∧ ∀ y ∈ U, ∃ γ : ℝ → M, γ 0 = y ∧ IsMIntegralCurveOn γ v (Ioo (-ε) ε)) :
    ∃ A : AddAction ℝ M, ∀ x : M, IsMIntegralCurve (fun t : ℝ => A.vadd t x) v := by
  obtain ⟨ε,hε,hU⟩ := exists_uniform_integral_curves_of_locally_uniform_compact v K hK hV
  apply exists_addAction_of_global_integral_curves v hv
  apply exists_isMIntegralCurve_of_isMIntegralCurveOn hv hε
  intro x
  by_cases hx : x ∈ K
  · exact hU x hx
  · exact ⟨fun _ => x,rfl,(isMIntegralCurve_const (hZero x hx)).isMIntegralCurveOn _⟩

end WP.Spectral.RelativeGeodesic
