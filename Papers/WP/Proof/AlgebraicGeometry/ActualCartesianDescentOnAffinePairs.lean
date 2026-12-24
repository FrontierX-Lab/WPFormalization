import Papers.WP.Proof.AlgebraicGeometry.ActualStableFamilyAffineOpenRestriction
import Mathlib.AlgebraicGeometry.Cover.Directed

/-! Cartesian descent along a locally directed basis of corresponding affine opens. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

namespace WP.AlgebraicGeometry.MarkedCurves

variable {X Y Z S T : Scheme.{0}} (y : T ⟶ S)

private abbrev PairChart := {i : T.affineOpens // ∃ j : S.affineOpens, i.val ≤ y ⁻¹ᵁ j.val}

private theorem pair_neighbourhood {U : T.Opens} {x : T} (hx : x ∈ U) :
    ∃ i : PairChart y, x ∈ i.val.val ∧ i.val.val ≤ U := by
  obtain ⟨V, hV, hxV, _⟩ := Opens.isBasis_iff_nbhd.mp S.isBasis_affineOpens
    (Opens.mem_top (y x))
  have he : x ∈ U ⊓ y ⁻¹ᵁ V := ⟨hx, hxV⟩
  obtain ⟨W, hW, hxW, h⟩ := Opens.isBasis_iff_nbhd.mp T.isBasis_affineOpens he
  exact ⟨⟨⟨W, hW⟩, ⟨⟨V, hV⟩, h.trans inf_le_right⟩⟩, hxW, h.trans inf_le_left⟩

private abbrev U : T.OpenCover :=
  .mkOfCovers (PairChart y) (fun i => Spec Γ(T, i.val.val)) (fun i => stableAffineOpenBase i.val)
    (fun x => by
      obtain ⟨i, hx, _⟩ := pair_neighbourhood y (Opens.mem_top x)
      refine ⟨i, ?_⟩
      change x ∈ (stableAffineOpenBase i.val).opensRange
      rw [IsAffineOpen.opensRange_fromSpec]
      exact hx)

private instance basisOrder : Preorder (U y).I₀ := inferInstanceAs (Preorder (PairChart y))

private instance basisDirected : (U y).LocallyDirected := by
  apply Scheme.Cover.LocallyDirected.ofIsBasisOpensRange
  · intro i j
    change _ ↔ (stableAffineOpenBase i.val).opensRange ≤ (stableAffineOpenBase j.val).opensRange
    rw [IsAffineOpen.opensRange_fromSpec, IsAffineOpen.opensRange_fromSpec]
    rfl
  · apply Opens.isBasis_iff_nbhd.mpr
    intro V x hx
    obtain ⟨i, hi, h⟩ := pair_neighbourhood y hx
    refine ⟨i.val.val, ⟨i, ?_⟩, hi, h⟩
    exact i.val.property.opensRange_fromSpec

variable (p : X ⟶ T) (q : Y ⟶ T) (r : Z ⟶ S) (c : X ⟶ Y) (g : X ⟶ Z)

private theorem glue_cartesian (D : T.OpenCover) [Category D.I₀] [D.LocallyDirected]
    (localMap : ∀ i : D.I₀, ∃ b : pullback q (D.f i) ⟶ Z,
      IsPullback b (pullback.snd q (D.f i)) r (D.f i ≫ y) ∧
      ∃ k : pullback p (D.f i) ⟶ pullback q (D.f i), Epi k ∧
        k ≫ pullback.fst q (D.f i) = pullback.fst p (D.f i) ≫ c ∧
        k ≫ b = pullback.fst p (D.f i) ≫ g) :
    ∃ b : Y ⟶ Z, IsPullback b q r y ∧ c ≫ b = g := by
  choose b hb k hk e f using localMap
  let A : X.OpenCover.{_} := D.pullback₁ p
  let B : Y.OpenCover.{_} := D.pullback₁ q
  have he (i : D.I₀) : k i ≫ B.f i = A.f i ≫ c := e i
  have hf (i : D.I₀) : k i ≫ b i = A.f i ≫ g := f i
  have agree {i j : B.I₀} (u : i ⟶ j) : Scheme.Cover.trans B u ≫ b j = b i := by
    let _ := hk i
    have t : k i ≫ Scheme.Cover.trans B u = Scheme.Cover.trans A u ≫ k j := by
      apply (cancel_mono (B.f j)).mp
      rw [Category.assoc, Scheme.Cover.trans_map B, he, Category.assoc, he,
        ← Category.assoc, Scheme.Cover.trans_map A]
    apply (cancel_epi (k i)).mp
    rw [← Category.assoc, t, Category.assoc, hf, ← Category.assoc, Scheme.Cover.trans_map A, hf]
  let a := Scheme.OpenCover.glueMorphismsOfLocallyDirected B b agree
  have ha (i : D.I₀) : B.f i ≫ a = b i :=
    Scheme.OpenCover.map_glueMorphismsOfLocallyDirected B b agree i
  refine ⟨a, ?_, ?_⟩
  · apply IsPullback.flip
    apply Scheme.isPullback_of_openCover q a y r D
    intro i
    rw [ha]
    exact (hb i).flip
  · apply Scheme.Cover.hom_ext A
    intro i
    rw [← Category.assoc, ← he, Category.assoc, ha, hf]

/-- It suffices to construct compatible Cartesian lifts on each corresponding
pair of affine charts. Local epimorphy forces agreement on every overlap. -/
theorem actualCartesianDescentOnAffinePairs
    (localMap : ∀ (i : T.affineOpens) (j : S.affineOpens), i.val ≤ y ⁻¹ᵁ j.val →
      ∃ b : pullback q (stableAffineOpenBase i) ⟶ Z,
        IsPullback b (pullback.snd q (stableAffineOpenBase i)) r (stableAffineOpenBase i ≫ y) ∧
        ∃ k : pullback p (stableAffineOpenBase i) ⟶ pullback q (stableAffineOpenBase i),
          Epi k ∧ k ≫ pullback.fst q (stableAffineOpenBase i) =
            pullback.fst p (stableAffineOpenBase i) ≫ c ∧
          k ≫ b = pullback.fst p (stableAffineOpenBase i) ≫ g) :
    ∃ b : Y ⟶ Z, IsPullback b q r y ∧ c ≫ b = g := by
  apply glue_cartesian y p q r c g (U y)
  intro i
  obtain ⟨j, h⟩ := (show PairChart y from i).property
  exact localMap i.val j h

end WP.AlgebraicGeometry.MarkedCurves
