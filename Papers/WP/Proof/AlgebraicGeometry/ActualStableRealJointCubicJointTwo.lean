import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicJointFifth

/-! An explicit disjoint pair of cusp collisions at scales s and s² reads the fifth-genus defect. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic

open WP.External Cutting WP.V5.GenuineChildCut WP.Analysis.DifferentialPolynomials
open Descendant Physical Physical.Weak Drop.MeasuredCut Quintic
open Filter
open scoped _root_.Topology

open Set

open Graft PairList Sweep Physical.Surgery Leading Leading.Fixed Function

def fifthPairs : Pairs (root (g := 5) (by decide) (2 + 2)) 2 where
  toFun x := ⟨if x.2 then ⟨x.1.val + 2, by change _ < 4; omega⟩
    else ⟨x.1.val, by change _ < 4; omega⟩,rfl⟩
  inj' := by
    rintro ⟨x,b⟩ ⟨y,c⟩ h
    have e := congrArg (fun z => z.val.val) h
    cases b <;> cases c <;> simp at e ⊢ <;> omega

def twoScales (s : ℝ) : Fin 2 → ℝ := ![s,s ^ 2]

theorem fifth_pair_limit :
    Tendsto (fun s : ℝ => boxMoment (boundaryValue 5 2) (Embedding.refl _)
        (fun _ => 1) (twoScales s) -
      jointMoment (g := 5) (n := 2) (by decide) fifthPairs (fun _ => 1) (twoScales s))
      (𝓝[>] 0) (𝓝 ((2 * Real.pi ^ 2) ^ 12 * mixedGap topologicalPsiTheory 5 [1,1] 12)) := by
  have hs (i : Fin 2) : Tendsto (fun u => twoScales u i) (𝓝[>] 0) (𝓝[>] 0) := by
    fin_cases i
    · exact tendsto_id
    change Tendsto (fun s : ℝ => s ^ 2) _ _
    refine tendsto_inf.mpr ⟨?_, tendsto_principal.mpr ?_⟩
    · simpa using ((show Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) from
        tendsto_id.mono_right nhdsWithin_le_nhds).pow 2)
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact pow_pos (show (0 : ℝ) < x from hx) _
  let p : Fin 2 ↪ Fin 2 := Embedding.refl _
  have he (i : Fin 2) : axisDegrees p (fun _ => 1) i = 1 :=
    p.injective.extend_apply (fun _ => 1) 0 i
  have h := joint_physical_gap (g := 5) (n := 2) (by decide) (by decide)
    topologicalPsiTheory p fifthPairs (fun _ => 1) hs
  norm_num [WP.dimension, Fin.sum_univ_two, List.ofFn_succ, he] at h
  exact h

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic
