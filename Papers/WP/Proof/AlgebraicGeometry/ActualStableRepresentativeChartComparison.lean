import Papers.WP.Proof.AlgebraicGeometry.ActualStableRepresentativeChartProduct

/-! Comparison schemes of the marked representatives are pullbacks of the original curves. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves.StableMarkedFamilyOver

private abbrev U := Spec (CommRingCat.of ℂ)
private abbrev M (g n : ℕ) := StableMarkedFamilyOver U g n

variable {g n : ℕ}

theorem chartProduct_bases_iso {A B P Q : M g n} (a : P ⟶ A) (b : P ⟶ B)
    (u : Q ⟶ A) (v : Q ⟶ B) (hp : isChartProduct a b) (hq : isChartProduct u v) :
    ∃ i : P.base ≅ Q.base, i.hom ≫ u.baseMap = a.baseMap ∧
      i.hom ≫ v.baseMap = b.baseMap := by
  obtain ⟨f, ⟨hf, hf'⟩, _⟩ := hq a b
  obtain ⟨k, ⟨hk, hk'⟩, _⟩ := hp u v
  have he : f ≫ k = 𝟙 P :=
    (hp a b).unique ⟨by rw [Category.assoc, hk, hf], by rw [Category.assoc, hk', hf']⟩
      ⟨Category.id_comp _, Category.id_comp _⟩
  have hu : k ≫ f = 𝟙 Q :=
    (hq u v).unique ⟨by rw [Category.assoc, hf, hk], by rw [Category.assoc, hf', hk']⟩
      ⟨Category.id_comp _, Category.id_comp _⟩
  exact ⟨⟨f.baseMap, k.baseMap, congrArg Arrow.baseMap he, congrArg Arrow.baseMap hu⟩,
    congrArg Arrow.baseMap hf, congrArg Arrow.baseMap hf'⟩

variable (h : 2 < 2 * g) (X : M g 1) (Y : M g 0)

private abbrev D := (forgetPointRepresentativeFunctor h).obj Y
private abbrev Z := (forgetPoint h).obj X

/-- Both original comparison schemes and both base projections are identified.
The right marked projection is followed by the projection of the actual curve. -/
theorem forgetPointRepresentative_span_iso {P Q : Scheme.{0}} [IsLocallyNoetherian P]
    [IsLocallyNoetherian Q]
    (C : MarkedChartSpan (Z h X).ground Y.ground (Z h X).family Y.family P)
    (E : MarkedChartSpan X.ground (D h Y).ground X.family (D h Y).family Q)
    (hc : C.Universal) (he : E.Universal) :
    ∃ i : P ≅ Q, i.hom ≫ E.left = C.left ∧
      i.hom ≫ E.right ≫ Y.family.prestable.projection = C.right := by
  obtain ⟨b, hb, hp⟩ := chartProduct_of_span (Z h X) Y C hc
  obtain ⟨v, hv, hq⟩ := chartProduct_of_span X (D h Y) E he
  obtain ⟨r, hr, hu⟩ := chartProduct_forgetPointRepresentative h (X := X)
    ((Z h X).pullMap C.left) b hp
  obtain ⟨i, hl, hk⟩ := chartProduct_bases_iso _ r _ v hr hq
  refine ⟨i, hl, ?_⟩
  exact (Category.assoc i.hom E.right _).symm.trans
    ((congrArg (· ≫ Y.family.prestable.projection)
      ((congrArg (i.hom ≫ ·) hv.symm).trans hk)).trans (hu.trans hb))

/-- A comparison with the diagonal expansion always exists. A locally
finite type chart suffices to make the new comparison locally Noetherian. -/
theorem forgetPointRepresentative_span [LocallyOfFiniteType Y.ground] :
    ∃ (Q : Scheme.{0})
      (E : MarkedChartSpan X.ground (D h Y).ground X.family (D h Y).family Q),
      E.Universal ∧ LocallyOfFiniteType E.left := by
  obtain ⟨V, ⟨e⟩, _, hf, _, _⟩ := exists_actualStableChartPullback X.ground
    (D h Y).ground X.family (D h Y).family (by omega)
  refine ⟨V.left, MarkedChartSpan.represented e, MarkedChartSpan.represented_universal e, ?_⟩
  let _ : IsProper Y.family.prestable.projection := Y.family.prestable.proper
  let _ : LocallyOfFiniteType (D h Y).ground := by
    change LocallyOfFiniteType (Y.family.prestable.projection ≫ Y.ground)
    infer_instance
  change LocallyOfFiniteType (V.hom ≫ pullback.fst X.ground (D h Y).ground)
  infer_instance

variable (A B : M g 0)

/-- The double chart of two marked representatives is Cartesian on both sides over
the double chart of the original families, with the same morphism of comparison schemes. -/
theorem forgetPointRepresentative_doubleSpan {P Q : Scheme.{0}} [IsLocallyNoetherian P]
    [IsLocallyNoetherian Q]
    (C : MarkedChartSpan A.ground B.ground A.family B.family P)
    (E : MarkedChartSpan (D h A).ground (D h B).ground (D h A).family (D h B).family Q)
    (hc : C.Universal) (he : E.Universal) :
    ∃ q : Q ⟶ P, IsPullback E.left q A.family.prestable.projection C.left ∧
      IsPullback E.right q B.family.prestable.projection C.right := by
  obtain ⟨b,hb,hp⟩ := chartProduct_of_span A B C hc
  obtain ⟨v,hv,hq⟩ := chartProduct_of_span (D h A) (D h B) E he
  let a := A.pullMap C.left
  obtain ⟨i,hl,hr⟩ := chartProduct_bases_iso _ v _ _ hq (chartProduct_representatives h hp)
  have hi : i.hom ≫ a.totalMap = E.left := by
    rw [forgetPointRepresentativeFunctor_base] at hl
    exact hl
  have hj : i.hom ≫ b.totalMap = E.right := by
    rw [forgetPointRepresentativeFunctor_base] at hr
    exact hr.trans hv
  let p := (A.pull C.left).family.prestable.projection
  let q : Q ⟶ P := i.hom ≫ p
  have H : IsPullback i.hom q p (𝟙 P) := IsPullback.of_horiz_isIso ⟨(Category.comp_id q).symm⟩
  refine ⟨q,?_,?_⟩
  · have L := H.paste_horiz a.square
    rw [hi, Category.id_comp] at L
    exact L
  · have R := H.paste_horiz b.square
    rw [hj, hb, Category.id_comp] at R
    exact R

end WP.AlgebraicGeometry.MarkedCurves.StableMarkedFamilyOver
