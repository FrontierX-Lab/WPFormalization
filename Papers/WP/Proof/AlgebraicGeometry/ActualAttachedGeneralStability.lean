import Papers.WP.Proof.AlgebraicGeometry.ActualAttachedRestrictedAutomorphisms


/-! Stability under attachment in arbitrary genus. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves.SepTree.Cutting

variable {K : Type} [Field K] {X Y Z T U : Scheme.{0}} {g d m n l : ℕ}
local notation "k" => Spec (CommRingCat.of K)


open TopologicalSpace

variable {p : X ⟶ Spec (CommRingCat.of K)} {q : Y ⟶ Spec (CommRingCat.of K)}
    {r : Z ⟶ Spec (CommRingCat.of K)}
    {a : Fin (m + 1) → (Spec (CommRingCat.of K) ⟶ X)}
    {b : Fin (l + 1) → (Spec (CommRingCat.of K) ⟶ Y)}
    {c : Fin n → (Spec (CommRingCat.of K) ⟶ Z)}
    {i : X ⟶ Z} {j : Y ⟶ Z}

/-- Finiteness by recording the two sets of component indices.  For a fixed
record, comparison with one representative embeds the fibre into the product
of the two finite automorphism groups. -/
theorem finite_with_labels [IsClosedImmersion i] [IsClosedImmersion j]
    [IsReduced X] [IsReduced Y] [IsReduced Z] (hP : PrestableFieldFibre p g)
    (hQ : PrestableFieldFibre q d) [IsProper r]
    (hi : i ≫ r = p) (hj : j ≫ r = q)
    (hs : IsPullback (a (Fin.last m)) (b (Fin.last l)) i j)
    (hc : Set.range i ∪ Set.range j = Set.univ)
    (ha : ∀ t, a t ≫ p = 𝟙 _) (hb : ∀ t, b t ≫ q = 𝟙 _)
    (h₁ : ∀ t : Fin m, ∃ s, c s = a t.castSucc ≫ i)
    (h₂ : ∀ t : Fin l, ∃ s, c s = b t.castSucc ≫ j)
    [Finite (MarkedFamilyIso p p a a)] [Finite (MarkedFamilyIso q q b b)] :
    Finite (MarkedFamilyIso r r c c) := by
  classical
  let : IsLocallyNoetherian Z := LocallyOfFiniteType.isLocallyNoetherian r
  let : CompactSpace ↥Z := QuasiCompact.compactSpace_of_compactSpace r
  let : IsNoetherian Z := ⟨⟩
  let t (e : MarkedFamilyIso r r c c) := (indices (i ≫ e.iso.hom),indices (j ≫ e.iso.hom))
  let H := Set (IrreducibleComponent Z) × Set (IrreducibleComponent Z)
  have hfib (z : H) : Finite {e // t e = z} := by
    by_cases h : Nonempty {e // t e = z}
    · obtain ⟨f⟩ := h
      have hr (e : {e // t e = z}) := restrict_pair hP hQ hi hj hs hc ha hb h₁ h₂ e.val f.val
        (congrArg Prod.fst (e.property.trans f.property.symm))
        (congrArg Prod.snd (e.property.trans f.property.symm))
      choose u v hu hv using hr
      apply Finite.of_injective (fun e => (u e,v e))
      intro e e' he
      obtain ⟨hU,hV⟩ := Prod.mk.inj he
      apply Subtype.ext
      apply MarkedFamilyIso.ext_iso
      apply Iso.ext
      apply (pushout_of_cover hs hc).hom_ext
      · rw [← hu e, ← hu e', hU]
      rw [← hv e, ← hv e', hV]
    let : IsEmpty {e // t e = z} := not_nonempty_iff.mp h
    infer_instance
  let : Finite (IrreducibleComponent Z) :=
    (NoetherianSpace.finite_irreducibleComponents (α := ↥Z)).to_subtype
  exact Finite.of_equiv _ (Equiv.sigmaFiberEquiv t)

/-- Attachment of two stable curves preserves stability in all genera. -/
theorem finite_glue_general [IsReduced X] [IsReduced Y] [IsReduced Z]
    (i : X ⟶ Z) (j : Y ⟶ Z) [IsClosedImmersion i] [IsClosedImmersion j]
    (hP : PrestableFieldFibre p g) (hQ : PrestableFieldFibre q d) [IsProper r]
    (hi : i ≫ r = p) (hj : j ≫ r = q)
    (hs : IsPullback (a (Fin.last m)) (b (Fin.last l)) i j)
    (hc : Set.range i ∪ Set.range j = Set.univ)
    (ha : ∀ t, a t ≫ p = 𝟙 _) (hb : ∀ t, b t ≫ q = 𝟙 _)
    [Finite (MarkedFamilyIso p p a a)] [Finite (MarkedFamilyIso q q b b)] :
    Finite (MarkedFamilyIso r r
      (Fin.addCases (fun t => a t.castSucc ≫ i) (fun t => b t.castSucc ≫ j))
      (Fin.addCases (fun t => a t.castSucc ≫ i) (fun t => b t.castSucc ≫ j))) := by
  apply finite_with_labels hP hQ hi hj hs hc ha hb
  · exact fun t => ⟨Fin.castAdd l t, by simp only [Fin.addCases_left]⟩
  exact fun t => ⟨Fin.natAdd m t, by simp only [Fin.addCases_right]⟩

end WP.AlgebraicGeometry.MarkedCurves.SepTree.Cutting
