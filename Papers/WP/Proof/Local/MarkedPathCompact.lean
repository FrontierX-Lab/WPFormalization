import Papers.WP.Proof.Local.MarkedPathChain
import Mathlib.Topology.UniformSpace.Ascoli

/-! Compact closure for simultaneous moduli with controlled initial values. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter
open scoped ENNReal Topology unitInterval
namespace WP.V5.Brownian.BC.OrdinaryOffspring.MarkedSpatialShape
open Common VertexRoot CyclicReroot WP.V5.Brownian.BC.Geometry OrdinarySpatialCylinder

def pathSet (B : ℝ) (r : ℕ → ℝ) : Set C(I, ℝ) :=
  {f | |f 0| ≤ B ∧ ∀ k : ℕ, f ∉ oscillates (r k) (1 / ((k:ℝ)+1))}

theorem pathSet_equi {r : ℕ → ℝ} (hr : ∀ k, 0 < r k) (B : ℝ) :
    Equicontinuous (fun f : pathSet B r => fun t : I => f.val t) := by
  apply UniformEquicontinuous.equicontinuous
  rw [Metric.uniformEquicontinuous_iff]
  intro ε hε
  obtain ⟨n,hn⟩ := exists_nat_one_div_lt hε
  refine ⟨r n,hr n,fun x y he f => ?_⟩
  exact lt_of_le_of_lt (le_of_not_gt fun hh => f.property.2 n ⟨x,y,he.le,hh⟩) hn

theorem pathSet_compact {r : ℕ → ℝ} (hr : ∀ k, 0 < r k) (B : ℝ) :
    IsCompact (closure (pathSet B r)) := by
  let Kc := {K : Set I | IsCompact K}
  have hu : ⋃₀ Kc = univ := by
    apply eq_univ_of_forall
    intro t
    exact mem_sUnion.mpr ⟨{t},isCompact_singleton,mem_singleton _⟩
  let : T2Space (UniformOnFun I ℝ Kc) := UniformOnFun.t2Space_of_covering hu
  let F (f : C(I, ℝ)) (t : I) := f t
  refine ArzelaAscoli.isCompact_closure_of_isClosedEmbedding (F := F)
    (𝔖 := Kc) (fun _ h => h)
    ContinuousMap.isUniformEmbedding_toUniformOnFunIsCompact.isClosedEmbedding ?_ ?_
  · exact fun _ _ => (pathSet_equi hr B).equicontinuousOn _
  intro K hK x hx
  have ht := tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)
  obtain ⟨n,hn⟩ := (ht.eventually_ge_atTop (1 / r 0)).exists
  refine ⟨Icc (-(2 ^ n + B)) (2 ^ n + B),isCompact_Icc,fun f hf => abs_le.mp ?_⟩
  have h₀ : f ∉ oscillates (r 0) 1 := by simpa using hf.2 0
  have he : dist x 0 ≤ 1 := by
    rw [Subtype.dist_eq,Real.dist_eq,show ((0 : I) : ℝ) = 0 by rfl,
      sub_zero,abs_of_nonneg x.property.1]
    exact x.property.2
  have hd := unit_path_chain h₀ n x 0 (he.trans ((div_le_iff₀ (hr 0)).mp hn))
  rw [Real.dist_eq] at hd
  exact (sub_le_iff_le_add.mp ((abs_sub_abs_le_abs_sub (f x) (f 0)).trans hd)).trans
    (add_le_add le_rfl hf.1)

end WP.V5.Brownian.BC.OrdinaryOffspring.MarkedSpatialShape
