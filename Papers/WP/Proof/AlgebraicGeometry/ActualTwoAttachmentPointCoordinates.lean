import Mathlib.Data.Fin.Basic
import Papers.WP.Proof.AlgebraicGeometry.ActualFiniteReducedSchemeRationalPoints

/-! Use the two original singular points and their ordered retained and exceptional
branches as coordinates, preserving the actual map of original points. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves

private abbrev pairMap {A : Type} (a b : A) (i : Fin 2) := if i = 0 then a else b

private theorem pairMap_injective {A : Type} {a b : A} (h : a ≠ b) :
    Function.Injective (pairMap a b) := by
  have split (x : Fin 2) : x = 0 ∨ x = 1 := by omega
  intro i j he
  rcases split i with rfl | rfl <;> rcases split j with rfl | rfl
  · rfl
  · exact (h (by simpa [pairMap] using he)).elim
  · exact (h (by simpa [pairMap] using he.symm)).elim
  · rfl

/-- List the original singular points with their prescribed order. -/
def actualTwoAttachmentPointEquiv {A : Type} (a b : A) (h : a ≠ b)
    (hCover : ∀ x, x = a ∨ x = b) : Fin 2 ≃ A :=
  Equiv.ofBijective (pairMap a b) ⟨pairMap_injective h, by
    intro x
    rcases hCover x with rfl | rfl
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩⟩

/-- List both original branches of each actual attachment while preserving the point map. -/
def actualTwoAttachmentBranchEquiv {A D : Type} (f : A → D) (e : Fin 2 ≃ D)
    (a b : Fin 2 → A) (hDistinct : ∀ i, a i ≠ b i)
    (ha : ∀ i, f (a i) = e i) (hb : ∀ i, f (b i) = e i)
    (hFibres : ∀ i x, f x = e i → x = a i ∨ x = b i) : Fin 2 × Fin 2 ≃ A := by
  let F (k : Fin 2 × Fin 2) := pairMap (a k.1) (b k.1) k.2
  have hF (k : Fin 2 × Fin 2) : f (F k) = e k.1 := by
    by_cases h : k.2 = 0
    · simpa [F, pairMap, h] using ha k.1
    · simpa [F, pairMap, h] using hb k.1
  refine Equiv.ofBijective F ⟨?_, ?_⟩
  · rintro ⟨i, j⟩ ⟨i', j'⟩ h
    have hi : i = i' := e.injective ((hF (i, j)).symm.trans
      ((congrArg f h).trans (hF (i', j'))))
    subst i'
    have hBranch : pairMap (a i) (b i) j = pairMap (a i) (b i) j' := h
    exact congrArg (Prod.mk i) (pairMap_injective (hDistinct i) hBranch)
  · intro x
    obtain ⟨i, hi⟩ := e.surjective (f x)
    rcases hFibres i x hi.symm with rfl | rfl
    · exact ⟨(i, 0), rfl⟩
    · exact ⟨(i, 1), rfl⟩

/-- The branch indexing commutes with the original map to the two singular points. -/
theorem actualTwoAttachmentBranchEquiv_over {A D : Type} (f : A → D) (e : Fin 2 ≃ D)
    (a b : Fin 2 → A) (hDistinct : ∀ i, a i ≠ b i)
    (ha : ∀ i, f (a i) = e i) (hb : ∀ i, f (b i) = e i)
    (hFibres : ∀ i x, f x = e i → x = a i ∨ x = b i) (i j : Fin 2) :
    f (actualTwoAttachmentBranchEquiv f e a b hDistinct ha hb hFibres (i, j)) = e i := by
  change f (pairMap (a i) (b i) j) = e i
  by_cases h : j = 0
  · simpa [pairMap, h] using ha i
  · simpa [pairMap, h] using hb i

end WP.AlgebraicGeometry.MarkedCurves
