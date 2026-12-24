import Papers.WP.Proof.AlgebraicGeometry.ActualClutchRationalIntersection

/-! Nodality of a reduced union glued at one rational smooth point on each side. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Prestable WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry.MarkedCurves.Clutch

variable {K : Type} [Field K] {X Y Z : Scheme.{0}}
local notation "k" => Spec (CommRingCat.of K)
local notation "o" => IsLocalRing.closedPoint K

theorem away_other [IsReduced Z] (r : Z ⟶ k) (i : X ⟶ Z) (j : Y ⟶ Z)
    [IsClosedImmersion i] [IsClosedImmersion j] (hi : AtWorstNodal (i ≫ r))
    (hc : Set.range i ∪ Set.range j = Set.univ) (x : Z) (hx : x ∉ Set.range j) :
    SmoothAt r x ∨ Nonempty (NodeNeighbourhood r x) := by
  let U : Z.Opens := ⟨(Set.range j)ᶜ, j.isClosedEmbedding.isClosed_range.isOpen_compl⟩
  apply unchanged r i hi U _ x hx
  intro z hz
  have h : z ∈ Set.range i ∪ Set.range j := by rw [hc]; trivial
  exact h.resolve_right hz

/-- The conclusion holds over the original field, without properness or an
algebraic closure hypothesis. -/
theorem atWorstNodal [IsReduced Z] (p : X ⟶ k) (q : Y ⟶ k) (r : Z ⟶ k)
    (a : k ⟶ X) (b : k ⟶ Y) (ha : a ≫ p = 𝟙 _) (hb : b ≫ q = 𝟙 _)
    (sa : SmoothSectionNeighbourhood p a) (sb : SmoothSectionNeighbourhood q b)
    (i : X ⟶ Z) (j : Y ⟶ Z) [IsClosedImmersion i] [IsClosedImmersion j]
    (hi : i ≫ r = p) (hj : j ≫ r = q) (h : IsPullback a b i j)
    (hc : Set.range i ∪ Set.range j = Set.univ) (hp : AtWorstNodal p) (hq : AtWorstNodal q) :
    AtWorstNodal r := by
  intro z
  by_cases hx : z ∈ Set.range i
  · by_cases hy : z ∈ Set.range j
    · obtain ⟨x, hx⟩ := hx
      obtain ⟨y, hy⟩ := hy
      obtain ⟨t, ht, _⟩ := Scheme.exists_preimage_of_isPullback h x y (hx.trans hy.symm)
      rw [Subsingleton.elim t (o)] at ht
      have he : (a ≫ i) o = z := (congrArg i ht).trans hx
      rw [← he]
      exact Or.inr (at_intersection p q r a b ha hb sa sb i j hi hj h hc hp hq)
    exact away_other r i j (hi.symm ▸ hp) hc z hy
  exact away_other r j i (hj.symm ▸ hq) ((Set.union_comm _ _).trans hc) z hx

end WP.AlgebraicGeometry.MarkedCurves.Clutch
