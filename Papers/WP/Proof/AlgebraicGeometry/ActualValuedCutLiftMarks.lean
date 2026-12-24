import Papers.WP.Proof.AlgebraicGeometry.ActualValuedSubtreeCut

/-! Separating a stable rational tree along its attaching points. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves.SepTree.Cutting

variable {K : Type} [Field K] {X Y Z T U : Scheme.{0}} {m n l : ℕ}
local notation "k" => Spec (CommRingCat.of K)


open WP.Geometry.ComponentStability WP.Geometry.ProjectiveNodeComponents
open WP.Geometry.NonzeroProjectiveLine RationalTree TopologicalSpace
open Scheme.IdealSheafData

def values (p : Y ⟶ X) (s : Fin n → (k ⟶ Y)) : Fin n → X :=
  fun i => p (s i (groundPoint K))

theorem disjoint_values {p : Y ⟶ X} {s : Fin n → (k ⟶ Y)}
    (h : Function.Injective (values p s)) :
    Pairwise (fun i j => Disjoint (Set.range (s i)) (Set.range (s j))) := by
  intro a b hne
  apply Set.disjoint_left.mpr
  rintro z ⟨u,rfl⟩ ⟨v,hv⟩
  rw [Subsingleton.elim v (groundPoint K), Subsingleton.elim u (groundPoint K)] at hv
  exact hne (h (congrArg p hv.symm))

variable {q : X ⟶ Spec (CommRingCat.of K)} {p : Y ⟶ X}
    {s : Fin n → (Spec (CommRingCat.of K) ⟶ Y)}

/-- Lift one block to its closed part, appending the attaching point
in the last position. The values are computed back on the original curve. -/
theorem lift_block [IsSeparated (p ≫ q)] [IsClosedImmersion p]
    (hs : ∀ j, s j ≫ p ≫ q = 𝟙 _)
    (i : U ⟶ Y) [IsClosedImmersion i] (u : k ⟶ U)
    (hu : (u ≫ i) ≫ p ≫ q = 𝟙 _) {x : X} (hx : (u ≫ i ≫ p) (groundPoint K) = x)
    (f : Fin m → Fin n) (hf : ∀ j, values p s (f j) ∈ Set.range (i ≫ p)) :
    ∃ a : Fin (m + 1) → (k ⟶ U), a (Fin.last m) = u ∧
      (∀ t, a t ≫ (i ≫ p) ≫ q = 𝟙 _) ∧ (∀ t, a t.castSucc ≫ i = s (f t)) ∧
      values (i ≫ p) a = Fin.snoc (values p s ∘ f) x := by
  have ha (j : Fin m) : ∃ v : k ⟶ U, v ≫ i = s (f j) := by
    have : IsClosedImmersion (s (f j)) := isClosedImmersion_of_comp_eq_id _ _ (hs (f j))
    apply reducedClosedImmersion_exists_lift_of_range_subset
    rintro _ ⟨z,rfl⟩
    obtain ⟨y,hy⟩ := hf j
    rw [Subsingleton.elim z (groundPoint K)]
    exact ⟨y,p.injective hy⟩
  choose b hb using ha
  let a : Fin (m + 1) → (k ⟶ U) := Fin.snoc b u
  have hl : a (Fin.last m) = u := by simp only [a, Fin.snoc_last]
  have he (j : Fin m) : a j.castSucc ≫ i = s (f j) := by
    simp only [a, Fin.snoc_castSucc, hb]
  refine ⟨a,hl,?_,he,?_⟩
  · intro j
    cases j using Fin.lastCases with
    | last => rw [hl, Category.assoc, ← Category.assoc u, hu]
    | cast j => rw [Category.assoc, ← Category.assoc (a _), he, hs]
  funext j
  change (a j ≫ i ≫ p) (groundPoint K) = _
  cases j using Fin.lastCases with
  | last => rw [Fin.snoc_last,hl,hx]
  | cast j =>
    rw [Fin.snoc_castSucc, ← Category.assoc, he]
    rfl

variable {V : Type} [CommRing V] [Algebra V K]

/-- Pull back an extension through an isomorphism of the original marked curve. -/
theorem Extends.iso {p : X ⟶ Spec (CommRingCat.of K)} {r : Y ⟶ k}
    {a : Fin n → (k ⟶ X)} {b : Fin n → (k ⟶ Y)}
    (h : Extends V K n Y r b) (e : X ≅ Y) (hg : e.hom ≫ r = p)
    (he : ∀ j, a j ≫ e.hom = b j) : Extends V K n X p a := by
  obtain ⟨D,u,hc,hs,hu⟩ := h
  refine ⟨D,e.hom ≫ u,?_,?_,?_⟩
  · exact (IsPullback.of_horiz_isIso (CommSq.mk
      (show e.hom ≫ r = p ≫ 𝟙 _ by rw [hg, Category.comp_id]))).paste_horiz hc
  · intro j
    rw [← hg, ← Category.assoc, he, hs]
  intro j
  rw [← Category.assoc, he, hu]

theorem Extends.reorder {p : X ⟶ Spec (CommRingCat.of K)} (a : Fin n → (k ⟶ X))
    (e : Fin m ≃ Fin n) (h : Extends V K m X p (a ∘ e)) : Extends V K n X p a := by
  have hmn : m = n := by simpa using Fintype.card_congr e
  subst n
  obtain ⟨D,u,hc,hs,hu⟩ := h
  refine ⟨relabelStableFamily D e.symm,u,hc,?_,?_⟩
  · intro j
    simpa only [Function.comp_apply, Equiv.apply_symm_apply] using hs (e.symm j)
  intro j
  change a j ≫ u = _ ≫ D.prestable.marks (e.symm j)
  simpa only [Function.comp_apply, Equiv.apply_symm_apply] using hu (e.symm j)

end WP.AlgebraicGeometry.MarkedCurves.SepTree.Cutting
