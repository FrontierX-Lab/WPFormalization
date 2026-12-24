import Papers.WP.Proof.Geometry.ComplexManifoldReal
import Mathlib.Geometry.Manifold.VectorBundle.Hom

/-! Restriction of scalars preserves the existing bundle atlas and its topology. -/
noncomputable section
open Bundle Set
open scoped ContDiff Manifold Topology
namespace WP.Geometry

variable {B F : Type*} {V : B → Type*}
  [TopologicalSpace B] [NormedAddCommGroup F] [NormedSpace ℂ F]
  [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F]
  [∀ p, AddCommGroup (V p)] [∀ p, Module ℂ (V p)]
  [∀ p, Module ℝ (V p)] [∀ p, IsScalarTower ℝ ℂ (V p)]
  [∀ p, TopologicalSpace (V p)] [TopologicalSpace (TotalSpace F V)]
  [FiberBundle F V] [VectorBundle ℂ F V]

theorem complexTrivialization_realLinear (e : Trivialization F (TotalSpace.proj : TotalSpace F V → B))
    [MemTrivializationAtlas e] : e.IsLinear ℝ := by
  constructor
  intro p hp
  let L := (e.linearEquivAt ℂ p hp).toLinearMap.restrictScalars ℝ
  exact ⟨L.map_add, L.map_smul⟩

omit [∀ p, IsScalarTower ℝ ℂ (V p)] in
theorem real_coordChange_restrict
    (e e' : Trivialization F (TotalSpace.proj : TotalSpace F V → B))
    [MemTrivializationAtlas e] [MemTrivializationAtlas e']
    [e.IsLinear ℝ] [e'.IsLinear ℝ] (p : B) (hp : p ∈ e.baseSet ∩ e'.baseSet) :
    (e.coordChangeL ℝ e' p : F →L[ℝ] F) =
      (e.coordChangeL ℂ e' p : F →L[ℂ] F).restrictScalars ℝ := by
  apply ContinuousLinearMap.ext
  intro v
  change e.coordChangeL ℝ e' p v = e.coordChangeL ℂ e' p v
  rw [Trivialization.coordChangeL_apply _ _ hp, Trivialization.coordChangeL_apply _ _ hp]

theorem complexVectorBundle_real : VectorBundle ℝ F V := by
  refine {
    trivialization_linear' := fun e _ => complexTrivialization_realLinear e
    continuousOn_coordChange' := ?_ }
  intro e e' _ _
  have := complexTrivialization_realLinear e
  have := complexTrivialization_realLinear e'
  have h := (ContinuousLinearMap.continuous_restrictScalars ℝ).comp_continuousOn
    (VectorBundle.continuousOn_coordChange' (R := ℂ) e e')
  exact h.congr (fun p hp => real_coordChange_restrict e e' p hp)

variable [ChartedSpace ℂ B] [VectorBundle ℝ F V]

omit [∀ p, IsScalarTower ℝ ℂ (V p)] in
/-- The original complex atlas, viewed over the reals, has the same smooth
transition maps after restricting their scalar-linear maps. -/
theorem complexSmoothVectorBundle_real {n : ℕ∞ω}
    [ContMDiffVectorBundle n F V 𝓘(ℂ)] : ContMDiffVectorBundle n F V 𝓘(ℝ,ℂ) := by
  constructor
  intro e e' _ _
  have h := contMDiffOn_coordChangeL (IB := 𝓘(ℂ)) (n := n) e e'
  have hr : ContMDiffOn 𝓘(ℝ,ℂ) 𝓘(ℝ,F →L[ℂ] F) n
      (fun p => (e.coordChangeL ℂ e' p : F →L[ℂ] F)) (e.baseSet ∩ e'.baseSet) := by
    intro p hp
    have hx := h.contMDiffAt ((e.open_baseSet.inter e'.open_baseSet).mem_nhds hp)
    apply ContMDiffAt.contMDiffWithinAt
    rw [contMDiffAt_iff] at hx ⊢
    exact ⟨hx.1, hx.2.restrict_scalars ℝ⟩
  have hh := (ContinuousLinearMap.restrictScalarsL ℂ F F ℝ ℝ).contMDiff.comp_contMDiffOn hr
  exact hh.congr (fun p hp => real_coordChange_restrict e e' p hp)

end WP.Geometry
