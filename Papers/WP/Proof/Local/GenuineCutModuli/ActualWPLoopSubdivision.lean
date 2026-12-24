import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Data.List.OfFn
import Mathlib.Topology.Subpath

/-! A subdivision at a common basepoint reads the actual ordered
loop classes in Mathlib's fundamental-group multiplication convention. -/

noncomputable section

namespace WP.Topology

variable {X G : Type*} [TopologicalSpace X] [Group G]

private theorem loop_cast_trans {a b c x : X}
    (P : Path.Homotopic.Quotient a b) (Q : Path.Homotopic.Quotient b c)
    (ha : x = a) (hb : x = b) (hc : x = c) :
    (P.cast ha hb).trans (Q.cast hb hc) = (P.trans Q).cast ha hc := by
  cases ha
  cases hb
  cases hc
  simp only [Path.Homotopic.Quotient.cast_rfl_rfl]

/-- Inverting the holonomy writes a positively traversed subdivided
loop as the product of the inverted segment holonomies in tape order. -/
theorem inverseHolonomy_eq_orderedProduct_of_subdivision {n : ℕ} {x : X}
    (ρ : FundamentalGroup X x →* G) (γ : Path x x) (t : Fin (n + 1) → unitInterval)
    (h₀ : t 0 = 0) (h₁ : t (Fin.last n) = 1) (h : ∀ i, γ (t i) = x) :
    (ρ (FundamentalGroup.fromPath (.mk γ)))⁻¹ =
      (List.ofFn fun i : Fin n =>
        (ρ (FundamentalGroup.fromPath
          ((Path.Homotopic.Quotient.mk (γ.subpath (t i.castSucc) (t i.succ))).cast
            (h i.castSucc).symm (h i.succ).symm)))⁻¹).prod := by
  let C (i j : Fin (n + 1)) : FundamentalGroup X x :=
    FundamentalGroup.fromPath
      ((Path.Homotopic.Quotient.mk (γ.subpath (t i) (t j))).cast (h i).symm (h j).symm)
  let L := List.ofFn fun i : Fin n => (ρ (C i.castSucc i.succ))⁻¹
  have hC (i j k : Fin (n + 1)) : C i k = C j k * C i j := by
    change _ = (C i j).toPath.trans (C j k).toPath
    unfold C
    rw [loop_cast_trans, Path.Homotopic.mk_subpath_trans_mk_subpath]
  have hRefl : C 0 0 = 1 := by
    unfold C
    rw [Path.subpath_self, FundamentalGroup.one_def, ← Path.Homotopic.Quotient.mk_cast,
      ← Path.Homotopic.Quotient.mk_refl]
    apply congrArg Path.Homotopic.Quotient.mk
    ext u
    change γ (t 0) = x
    exact h 0
  have hRead (i : Fin (n + 1)) : (ρ (C 0 i))⁻¹ = (L.take i.val).prod := by
    induction i using Fin.induction with
    | zero =>
      change (ρ (C 0 0))⁻¹ = (L.take 0).prod
      have hOne : ρ (C 0 0) = 1 := (congrArg ρ hRefl).trans (ρ.map_one)
      rw [hOne, inv_one, List.take_zero, List.prod_nil]
    | succ j ih =>
      have hj : j.val < L.length := by simpa only [L, List.length_ofFn] using j.isLt
      change (ρ (C 0 j.succ))⁻¹ = (L.take (j.val + 1)).prod
      rw [hC 0 j.castSucc j.succ, map_mul, mul_inv_rev, ih, List.prod_take_succ _ _ hj]
      simp only [L, Fin.val_castSucc, List.getElem_ofFn]
  have hWhole : C 0 (Fin.last n) = FundamentalGroup.fromPath (.mk γ) := by
    unfold C
    rw [← Path.Homotopic.Quotient.mk_cast]
    apply congrArg (fun P : Path x x => FundamentalGroup.fromPath (.mk P))
    ext u
    change γ (Set.Icc.convexComb (t 0) (t (Fin.last n)) u) = γ u
    rw [h₀, h₁]
    congr 1
    apply Subtype.ext
    simp
  have hL : L.take (Fin.last n).val = L :=
    List.take_of_length_le (by simp [L])
  simpa only [hWhole, hL] using hRead (Fin.last n)

end WP.Topology
