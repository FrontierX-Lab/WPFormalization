import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Algebra.Module.Determinant

/-! Complete a singular endomorphism by a map into a complementary subspace. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Filter Module Set Metric
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Surface

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem complete_singular (L : E →L[ℝ] E) (hL : L.det = 0) :
    ∃ (W : Submodule ℝ E) (A : E →L[ℝ] E) (v : E),
      IsCompl (LinearMap.range L.toLinearMap) W ∧
      (∀ z, A z ∈ W) ∧ Function.Injective (L + A) ∧ v ∈ W ∧ v ≠ 0 := by
  let B := L.toLinearMap
  obtain ⟨W,hW⟩ := (LinearMap.range B).exists_isCompl
  have he : finrank ℝ (LinearMap.ker B) = finrank ℝ W :=
    Nat.add_left_cancel (B.finrank_range_add_finrank_ker.trans
      (Submodule.finrank_add_eq_of_isCompl hW).symm)
  obtain ⟨e⟩ := FiniteDimensional.nonempty_linearEquiv_iff_finrank_eq.mpr he
  obtain ⟨T,hT⟩ := e.toLinearMap.exists_extend
  let A := (W.subtype.comp T).toContinuousLinearMap
  have ha (u : E) : A u ∈ W := (T u).property
  have hn : W ≠ ⊥ := by
    intro hw
    rw [hw] at hW
    have htop : LinearMap.range B = ⊤ := by simpa using hW.sup_eq_top
    exact (LinearMap.range_lt_top_of_det_eq_zero hL).ne htop
  obtain ⟨v,hv,hv'⟩ := W.ne_bot_iff.mp hn
  refine ⟨W,A,v,hW,ha,?_,hv,hv'⟩
  apply (injective_iff_map_eq_zero _).mpr
  intro u hu
  change B u + A u = 0 at hu
  have hb : B u = 0 :=
    Submodule.disjoint_def.mp hW.disjoint (B u) (LinearMap.mem_range_self _ u)
      ((eq_neg_of_add_eq_zero_left hu).symm ▸ W.neg_mem (ha u))
  have h₀ : A u = 0 := by rwa [hb,zero_add] at hu
  let z : LinearMap.ker B := ⟨u,hb⟩
  have hz : T u = e z := DFunLike.congr_fun hT z
  have ht : e z = 0 := hz.symm.trans (Subtype.ext h₀)
  exact congrArg Subtype.val (e.injective (ht.trans (map_zero e).symm))

theorem complementary_range {B : E →L[ℝ] E} {W : Submodule ℝ E}
    (hW : IsCompl (LinearMap.range B.toLinearMap) W)
    (L A : E →L[ℝ] E) (hA : ∀ z, A z ∈ W)
    (hr : finrank ℝ (LinearMap.range L.toLinearMap) ≤
      finrank ℝ (LinearMap.range B.toLinearMap))
    (hs : Function.Surjective (L + A)) : Disjoint (LinearMap.range L.toLinearMap) W := by
  have ht : LinearMap.range L.toLinearMap ⊔ W = ⊤ := by
    apply top_unique
    intro z _
    obtain ⟨u,rfl⟩ := hs z
    exact Submodule.mem_sup.mpr ⟨L u,LinearMap.mem_range_self _ u,A u,hA u,rfl⟩
  have hd := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.range L.toLinearMap) W
  rw [ht,finrank_top] at hd
  have he := Submodule.finrank_add_eq_of_isCompl hW
  rw [disjoint_iff,← Submodule.finrank_eq_zero]
  omega

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Surface
