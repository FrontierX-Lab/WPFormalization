import Papers.WP.Proof.AlgebraicGeometry.MarkedStableFamilies
import Papers.WP.Proof.Geometry.Node.ActualProjectiveLineThreePointNormalization

/-! The original projective line has infinitely many automorphisms fixing
two original rational point morphisms over an infinite field. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory Polynomial
open WP.Geometry.NonzeroProjectiveLine WP.Geometry.ProjectiveNodeComponents
open WP.Geometry.ProjectiveLineSpecialPoints

namespace WP.AlgebraicGeometry.MarkedCurves

variable (K : Type) [Field K]

private theorem affinePoint_injective : Function.Injective (affinePoint K) := by
  let : IsOpenImmersion (lineChartEmbedding K) := lineChartEmbedding_isOpenImmersion K
  intro a b h
  have hc := Spec.map_injective ((cancel_mono (lineChartEmbedding K)).mp h)
  exact (aeval_X a).symm.trans <| (congrArg
    (fun f : CommRingCat.of (Polynomial K) ⟶ CommRingCat.of K => f.hom Polynomial.X) hc).trans
      (aeval_X b)

private theorem affinePoint_ground (a : K) :
    affinePoint K a ≫ lineStructureMorphism K = 𝟙 _ := by
  change (Spec.map (CommRingCat.ofHom (aeval a).toRingHom) ≫ linePolynomialChart K false) ≫
    lineStructureMorphism K = _
  rw [Category.assoc, linePolynomialChart_ground, ← Spec.map_comp, ← Spec.map_id]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro c
  exact Polynomial.aeval_C _ c

private abbrev FieldPoint := Spec (CommRingCat.of K) ⟶ projectiveLine K

private abbrev FixesPair (p q : FieldPoint K) :=
  {e : projectiveLine K ≅ projectiveLine K //
    e.hom ≫ lineStructureMorphism K = lineStructureMorphism K ∧ p ≫ e.hom = p ∧ q ≫ e.hom = q}

private theorem normalizePair [Infinite K] (p q : FieldPoint K)
    (hp : p ≫ lineStructureMorphism K = 𝟙 _) (hq : q ≫ lineStructureMorphism K = 𝟙 _)
    (hne : p ≠ q) :
    ∃ E : projectiveLine K ≅ projectiveLine K,
      E.hom ≫ lineStructureMorphism K = lineStructureMorphism K ∧
        p ≫ E.hom = affinePoint K 0 ∧ q ≫ E.hom = infinityPoint K := by
  have hAvoid := (Set.infinite_univ (α := K)).sdiff
    (Set.Finite.preimage (affinePoint_injective K).injOn ((Set.finite_singleton q).insert p))
  obtain ⟨c, hc⟩ := hAvoid.nonempty
  have hcp : affinePoint K c ≠ p := fun h => hc.2 (by simp [h])
  have hcq : affinePoint K c ≠ q := fun h => hc.2 (by simp [h])
  let s : Fin 3 → (Spec (CommRingCat.of K) ⟶ projectiveLine K) := ![p, affinePoint K c, q]
  have hs (i : Fin 3) : s i ≫ lineStructureMorphism K = 𝟙 _ := by
    fin_cases i
    · exact hp
    · exact affinePoint_ground K c
    · exact hq
  have hS : Function.Injective s := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> first
      | rfl
      | exact (hne hij).elim
      | exact (hne hij.symm).elim
      | exact (hcp hij).elim
      | exact (hcp hij.symm).elim
      | exact (hcq hij).elim
      | exact (hcq hij.symm).elim
  obtain ⟨E, ⟨hGround, hMark⟩, _⟩ := original_projectiveLine_three_point_normalization K s hs hS
  exact ⟨E, hGround, hMark 0, hMark 2⟩

private theorem scaling_infinite [Infinite K] :
    Infinite (FixesPair K (affinePoint K 0) (infinityPoint K)) := by
  let U := (Set.univ : Set K) \ {0}
  let : Infinite U := Set.infinite_coe_iff.mpr (Set.infinite_univ.sdiff (Set.finite_singleton 0))
  have hUnit (u : U) : (u : K) ≠ 0 := fun h => u.property.2 h
  have hFixZero (u : U) : affinePoint K 0 ≫ lineAffineMorphism K u 0 (hUnit u) =
      affinePoint K 0 := by
    rw [affinePoint_lineAffineMorphism, mul_zero, add_zero]
  let C (u : U) : FixesPair K (affinePoint K 0) (infinityPoint K) :=
    ⟨lineAffineIso K u 0 (hUnit u), lineAffineMorphism_ground K u 0 (hUnit u),
      hFixZero u, infinityPoint_lineAffineMorphism K u 0 (hUnit u)⟩
  apply Infinite.of_injective C
  intro u v huv
  have h := congrArg (fun e : FixesPair K (affinePoint K 0) (infinityPoint K) =>
    affinePoint K 1 ≫ e.val.hom) huv
  change affinePoint K 1 ≫ lineAffineMorphism K u 0 (hUnit u) =
    affinePoint K 1 ≫ lineAffineMorphism K v 0 (hUnit v) at h
  simp only [affinePoint_lineAffineMorphism, mul_one, add_zero] at h
  exact Subtype.ext (affinePoint_injective K h)

private theorem conjugation_injective {C : Type*} [Category C] {X : C} (e : X ≅ X) :
    Function.Injective (fun a : X ≅ X => e.trans (a.trans e.symm)) := by
  intro a b h
  apply Iso.ext
  apply (cancel_mono e.inv).mp
  apply (cancel_epi e.hom).mp
  simpa only [Iso.trans_hom, Iso.symm_hom, Category.assoc] using congrArg Iso.hom h

/-- On the original projective line, fixing two distinct rational sections
still allows infinitely many actual automorphisms over the original field. -/
theorem actualProjectiveLine_twoPointStabilizer_infinite [Infinite K]
    (p q : Spec (CommRingCat.of K) ⟶ projectiveLine K)
    (hp : p ≫ lineStructureMorphism K = 𝟙 _) (hq : q ≫ lineStructureMorphism K = 𝟙 _)
    (hne : p ≠ q) :
    Infinite {e : projectiveLine K ≅ projectiveLine K //
      e.hom ≫ lineStructureMorphism K = lineStructureMorphism K ∧
        p ≫ e.hom = p ∧ q ≫ e.hom = q} := by
  obtain ⟨E, hGround, hP, hQ⟩ := normalizePair K p q hp hq hne
  have hInv : E.inv ≫ lineStructureMorphism K = lineStructureMorphism K :=
    (congrArg (E.inv ≫ ·) hGround.symm).trans (E.inv_hom_id_assoc _)
  let V := FixesPair K (affinePoint K 0) (infinityPoint K)
  have : Infinite V := scaling_infinite K
  let G (e : V) : FixesPair K p q :=
    ⟨E.trans (e.val.trans E.symm), by
      change (E.hom ≫ e.val.hom ≫ E.inv) ≫ lineStructureMorphism K = _
      rw [Category.assoc, Category.assoc, hInv, e.property.1, hGround], by
      change p ≫ (E.hom ≫ e.val.hom ≫ E.inv) = p
      rw [← Category.assoc, hP, ← Category.assoc, e.property.2.1,
        ← hP, Category.assoc, E.hom_inv_id, Category.comp_id], by
      change q ≫ (E.hom ≫ e.val.hom ≫ E.inv) = q
      rw [← Category.assoc, hQ, ← Category.assoc, e.property.2.2,
        ← hQ, Category.assoc, E.hom_inv_id, Category.comp_id]⟩
  exact Infinite.of_injective G (fun a b hab =>
    Subtype.ext (conjugation_injective E (congrArg Subtype.val hab)))

/-- An actual projective-line component contradicts finite marked
automorphisms when its two-point stabilizer extends to the whole curve. -/
theorem finiteMarkedAutomorphisms_preclude_twoPointComponent [Infinite K]
    {X : Scheme.{0}} {n : ℕ} (q : X ⟶ Spec (CommRingCat.of K))
    (s : Fin n → (Spec (CommRingCat.of K) ⟶ X)) [Finite (MarkedFamilyIso q q s s)]
    (j : projectiveLine K ⟶ X) [IsClosedImmersion j]
    (a b : Spec (CommRingCat.of K) ⟶ projectiveLine K)
    (ha : a ≫ lineStructureMorphism K = 𝟙 _) (hb : b ≫ lineStructureMorphism K = 𝟙 _)
    (hab : a ≠ b)
    (extend : ∀ e : {E : projectiveLine K ≅ projectiveLine K //
        E.hom ≫ lineStructureMorphism K = lineStructureMorphism K ∧
          a ≫ E.hom = a ∧ b ≫ E.hom = b},
        ∃ w : MarkedFamilyIso q q s s, j ≫ w.iso.hom = e.val.hom ≫ j) : False := by
  let : Infinite (FixesPair K a b) :=
    actualProjectiveLine_twoPointStabilizer_infinite K a b ha hb hab
  let F (e : FixesPair K a b) : MarkedFamilyIso q q s s := (extend e).choose
  have hF : Function.Injective F := by
    intro u v eq
    apply Subtype.ext
    apply Iso.ext
    apply (cancel_mono j).mp
    calc
      u.val.hom ≫ j = j ≫ (F u).iso.hom := (extend u).choose_spec.symm
      _ = j ≫ (F v).iso.hom := congrArg (fun w => j ≫ w.iso.hom) eq
      _ = v.val.hom ≫ j := (extend v).choose_spec
  let : Finite (FixesPair K a b) := Finite.of_injective F hF
  exact _root_.not_finite (FixesPair K a b)

end WP.AlgebraicGeometry.MarkedCurves
