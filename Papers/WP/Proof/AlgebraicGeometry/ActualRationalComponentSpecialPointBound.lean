import Papers.WP.Proof.AlgebraicGeometry.ActualTrinionComponentPushoutExtensions
import Papers.WP.Proof.AlgebraicGeometry.ActualTrinionComponentTwoPointStabilizer

/-! A smooth rational component of an actual stable marked curve
requires at least three distinct rational special points. -/

noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Polynomial
open WP.Geometry.NonzeroProjectiveLine WP.Geometry.ProjectiveNodeComponents
open WP.Geometry.ProjectiveLineSpecialPoints

namespace WP.AlgebraicGeometry.MarkedCurves

variable (K : Type) [Field K]

private abbrev FieldPoint := Spec (CommRingCat.of K) ⟶ projectiveLine K

private theorem originalAffinePoint_over (t : K) :
    affinePoint K t ≫ lineStructureMorphism K = 𝟙 _ := by
  change (Spec.map (CommRingCat.ofHom (aeval t).toRingHom) ≫ linePolynomialChart K false) ≫
    lineStructureMorphism K = _
  rw [Category.assoc, linePolynomialChart_ground, ← Spec.map_comp, ← Spec.map_id]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro r
  exact Polynomial.aeval_C _ r

private theorem originalStandardPoints_distinct : affinePoint K 0 ≠ affinePoint K 1 := by
  intro h
  let z := IsLocalRing.closedPoint K
  have h₁ : affinePoint K 0 z ∈ Set.range (affinePoint K 1) := by
    rw [h]
    exact Set.mem_range_self z
  exact Set.disjoint_left.mp (zero_one_disjoint K) (Set.mem_range_self z) h₁

private theorem smallSpecialSet_pair (S : Finset (FieldPoint K))
    (hGround : ∀ x ∈ S, x ≫ lineStructureMorphism K = 𝟙 _)
    (hSmall : S.card ≤ 2) :
    ∃ a b : FieldPoint K, a ≫ lineStructureMorphism K = 𝟙 _ ∧
      b ≫ lineStructureMorphism K = 𝟙 _ ∧ a ≠ b ∧ ∀ t ∈ S, t = a ∨ t = b := by
  classical
  have hCases : S.card = 0 ∨ S.card = 1 ∨ S.card = 2 := by omega
  rcases hCases with h₀ | h₁ | h₂
  · refine ⟨affinePoint K 0, affinePoint K 1, originalAffinePoint_over K 0,
      originalAffinePoint_over K 1, originalStandardPoints_distinct K, ?_⟩
    rw [Finset.card_eq_zero.mp h₀]
    simp
  · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp h₁
    rcases eq_or_ne a (affinePoint K 0) with rfl | ha
    · exact ⟨_, _, originalAffinePoint_over K 0, originalAffinePoint_over K 1,
        originalStandardPoints_distinct K, fun t ht => Or.inl (Finset.mem_singleton.mp ht)⟩
    · exact ⟨a, _, hGround a (Finset.mem_singleton_self a), originalAffinePoint_over K 0,
        ha, fun t ht => Or.inl (Finset.mem_singleton.mp ht)⟩
  · obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp h₂
    refine ⟨a, b, hGround a (by simp), hGround b (by simp), hab, ?_⟩
    intro t ht
    exact Finset.mem_insert.mp ht |>.imp_right Finset.mem_singleton.mp

variable [Infinite K]

/-- Finite marked automorphisms force at least three special points on an
actual projective-line component whose schematic attachment is a coproduct
of field points. The supplied finite set contains every attaching point and
every marked point carried by that component. -/
theorem actualRationalComponent_specialPoints_card_ge_three
    {W B X : Scheme.{0}} {n : ℕ} {α : Type}
    (q : X ⟶ Spec (CommRingCat.of K))
    (s : Fin n → (Spec (CommRingCat.of K) ⟶ X)) [Finite (MarkedFamilyIso q q s s)]
    (i : W ⟶ projectiveLine K) (k : W ⟶ B) (j : projectiveLine K ⟶ X) (l : B ⟶ X)
    [IsClosedImmersion j] (square : IsPushout i k j l)
    (hOver : j ≫ q = lineStructureMorphism K)
    (S : Finset (FieldPoint K)) (hGround : ∀ x ∈ S, x ≫ lineStructureMorphism K = 𝟙 _)
    (a : α → FieldPoint K) (hA : ∀ x, a x ∈ S)
    (e : (∐ fun _ : α => Spec (CommRingCat.of K)) ≅ W)
    (hAttach : e.hom ≫ i = Sigma.desc a)
    (hMarks : ∀ m, (∃ t ∈ S, t ≫ j = s m) ∨
      ∃ t : Spec (CommRingCat.of K) ⟶ B, t ≫ l = s m) : 3 ≤ S.card := by
  by_contra! h
  obtain ⟨u, v, hu, hv, huv, hPair⟩ := smallSpecialSet_pair K S hGround (by omega)
  apply finiteMarkedAutomorphisms_preclude_twoPointComponent K q s j u v hu hv huv
  intro t
  have hFix (p : FieldPoint K) (hp : p ∈ S) : p ≫ t.val.hom = p := by
    rcases hPair p hp with rfl | rfl
    · exact t.property.2.1
    · exact t.property.2.2
  have hFixAttachment : i ≫ t.val.hom = i := by
    apply (cancel_epi e.hom).mp
    rw [← Category.assoc, hAttach]
    apply Sigma.hom_ext
    intro a₀
    rw [← Category.assoc, Sigma.ι_comp_desc]
    exact hFix (a a₀) (hA a₀)
  apply exists_markedFamilyAutomorphism_of_componentPushout i k j l square q s t.val
    (by rw [hOver, t.property.1]) hFixAttachment
  intro m
  rcases hMarks m with ⟨p, hp, hm⟩ | hm
  · exact Or.inl ⟨p, hm, hFix p hp⟩
  · exact Or.inr hm

end WP.AlgebraicGeometry.MarkedCurves
