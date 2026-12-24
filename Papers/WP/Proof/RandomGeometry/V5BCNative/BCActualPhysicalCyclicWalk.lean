import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualPhysicalPortTurn

/-! Once their initial sides agree, two actual walks through the same
sewn finite tree agree by uniqueness of each local turn. -/

set_option autoImplicit false

namespace WP.V5.Brownian.BC

open Common VertexRoot CyclicReroot FiniteForestCoding

private def contourIndexModulo (n : ℕ) (h : 0 < n) (k : ℕ) : Fin n :=
  ⟨k % n,Nat.mod_lt _ h⟩

private theorem contourIndexModulo_succ (n : ℕ) (h : 0 < n) (k : ℕ) :
    (⟨((contourIndexModulo n h k).val + 1) % n,Nat.mod_lt _ h⟩ : Fin n) =
      contourIndexModulo n h (k + 1) := by
  apply Fin.ext
  change (k % n + 1) % n = (k + 1) % n
  rw [Nat.mod_add_mod]

/-- The exact cyclic rotation principle for walks of original indexed
contour sides. The two walks are allowed different starting sides. -/
theorem indexedContourWalk_translate (s : Shape) {D : ℕ} (hD : 0 < D)
    (A B : Fin D → VertexIndex s × Fin 3) (k : Fin D)
    (walkA : ∀ j, indexedContourTurn s (A j) (A ⟨(j.val + 1) % D,Nat.mod_lt _ hD⟩))
    (walkB : ∀ j, indexedContourTurn s (B j) (B ⟨(j.val + 1) % D,Nat.mod_lt _ hD⟩))
    (hRoot : A k = B ⟨0,hD⟩) (i : Fin D) :
    A ⟨(k.val + i.val) % D,Nat.mod_lt _ hD⟩ = B i := by
  let atIndex := contourIndexModulo D hD
  have h (j : ℕ) : A (atIndex (k.val + j)) = B (atIndex j) := by
    induction j with
    | zero =>
      have hk : atIndex k.val = k := Fin.ext (Nat.mod_eq_of_lt k.isLt)
      have h0 : atIndex 0 = ⟨0,hD⟩ := Fin.ext (Nat.zero_mod D)
      simpa only [Nat.add_zero,hk,h0] using hRoot
    | succ j hj =>
      have hA := walkA (atIndex (k.val + j))
      have hB := walkB (atIndex j)
      rw [contourIndexModulo_succ] at hA hB
      rw [hj] at hA
      exact indexedContourTurn_unique hA hB
  have hi : atIndex i.val = i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
  exact (h i.val).trans (congrArg B hi)

end WP.V5.Brownian.BC
