import Papers.WP.Proof.AlgebraicGeometry.StableMarkedFamilyRelabeling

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


/-- An assertion about an ordered marked scheme over a field. -/
abbrev Goal (K : Type) [Field K] :=
  ∀ (n : ℕ) (X : Scheme.{0}), (X ⟶ Spec (CommRingCat.of K)) →
    (Fin n → (Spec (CommRingCat.of K) ⟶ X)) → Prop

/-- An actual extension to a stable marked family over the given base ring,
with a Cartesian identification of the marked generic fibre. -/
def Extends (V : Type) [CommRing V] (K : Type) [Field K] [Algebra V K] : Goal K :=
  fun n X p s => ∃ (D : StableMarkedCurveFamily (Spec (CommRingCat.of V)) 0 n)
    (u : X ⟶ D.prestable.curve),
    IsPullback u p D.prestable.projection (Spec.algebraMap V K) ∧
      (∀ i, s i ≫ p = 𝟙 _) ∧ ∀ i, s i ≫ u = Spec.algebraMap V K ≫ D.prestable.marks i

/-- Gluing along the last section of each family, with the two remaining
blocks of labels kept in their original order. -/
def Glue (P : Goal K) : Prop :=
  ∀ {m l : ℕ} {X Y Z : Scheme.{0}} {p : X ⟶ k} {q : Y ⟶ k} {r : Z ⟶ k}
    {a : Fin (m+1) → (k ⟶ X)} {b : Fin (l+1) → (k ⟶ Y)} (i : X ⟶ Z) (j : Y ⟶ Z),
    2 ≤ m → 2 ≤ l → i ≫ r = p → j ≫ r = q →
    IsPushout (a (Fin.last m)) (b (Fin.last l)) i j →
    P (m+1) X p a → P (l+1) Y q b →
    P (m+l) Z r (Fin.addCases (fun t => a t.castSucc ≫ i) (fun t => b t.castSucc ≫ j))

end WP.AlgebraicGeometry.MarkedCurves.SepTree.Cutting
