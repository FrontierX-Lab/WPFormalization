import Papers.WP.Proof.AlgebraicGeometry.ActualAtlasTripleCompatibility

/-! The factorization and cocycle equations of an actual finite atlas
descend simultaneously to one coefficient stage. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves
namespace ActualAtlasSpans

variable {S : Scheme.{0}} {J I : Type} [Category.{0} I] [IsCofiltered I]
  (P : ActualAtlasSpans S J)
  (D : I ⥤ Scheme.{0}) (t : D ⟶ (Functor.const I).obj S)
  (c : Cone D) (q : c.pt ⟶ S) (hq : ∀ i, c.π.app i ≫ t.app i = q)

private abbrev Three := J × J × J

private abbrev C {X : Scheme.{0}} (p : X ⟶ S) :=
  actualBaseChangedAffineTransitionCone D t p c q hq

omit [IsCofiltered I] in
private theorem naturalFirst (i : I) (x : Three (J := J)) :
    (P.tripleCone D t c q hq x).π.app i ≫ P.scalarTripleFirst (t.app i) x =
      P.scalarTripleFirst q x ≫ (C D t c q hq (P.overlapBase x.1 x.2.1)).π.app i :=
  actualBaseChangedAffineTransitionCone_scalarChartMap D t _ _ _ _ c q hq i

omit [IsCofiltered I] in
private theorem naturalSecond (i : I) (x : Three (J := J)) :
    (P.tripleCone D t c q hq x).π.app i ≫ P.scalarTripleSecond (t.app i) x =
      P.scalarTripleSecond q x ≫ (C D t c q hq (P.overlapBase x.1 x.2.2)).π.app i :=
  actualBaseChangedAffineTransitionCone_scalarChartMap D t _ _ _ _ c q hq i

omit [IsCofiltered I] in
private theorem naturalTransition (i : I) (x : Three (J := J)) :
    (C D t c q hq (P.overlapBase x.1 x.2.1)).π.app i ≫
        (P.baseChange (t.app i)).transition x.1 x.2.1 =
      (P.baseChange q).transition x.1 x.2.1 ≫
        (C D t c q hq (P.overlapBase x.2.1 x.1)).π.app i :=
  actualBaseChangedAffineTransitionCone_scalarChartMap D t _ _ _
    (P.transition_ground x.1 x.2.1) c q hq i

/-- The two kinds of triple compatibility equations of a finite atlas
hold at the same finite stage, with the original triple maps preserved. -/
theorem exists_actualAtlasTripleCompatibility_at_finiteStage [Finite J]
    [∀ {i j : I} (u : i ⟶ j), IsAffineHom (D.map u)]
    [∀ i : I, CompactSpace ↥(D.obj i)] [∀ i : I, QuasiSeparatedSpace (D.obj i)]
    [∀ x, QuasiCompact (P.tripleBaseAt x)]
    [∀ x, QuasiSeparated (P.tripleBaseAt x)]
    [∀ x, LocallyOfFinitePresentation (P.tripleBaseAt x)]
    [∀ j k, LocallyOfFiniteType (P.overlapBase j k)]
    (hc : IsLimit c)
    (a : ∀ x, (P.baseChange q).tripleAt x ⟶ (P.baseChange q).tripleAt (rotate x))
    (ha : ∀ x, a x ≫ (P.baseChange q).tripleBaseAt (rotate x) =
      (P.baseChange q).tripleBaseAt x)
    (hFac : ∀ x, a x ≫ pullback.snd _ _ = pullback.fst _ _ ≫
      (P.baseChange q).transition x.1 x.2.1)
    (hCocycle : ∀ x, a x ≫ a (rotate x) ≫ a (rotate (rotate x)) = 𝟙 _) :
    ∃ (i : I) (b : ∀ x, pullback (t.app i) (P.tripleBaseAt x) ⟶
        pullback (t.app i) (P.tripleBaseAt (rotate x))),
      (∀ x, b x ≫ P.scalarTripleSecond (t.app i) (rotate x) =
        P.scalarTripleFirst (t.app i) x ≫ (P.baseChange (t.app i)).transition x.1 x.2.1) ∧
      (∀ x, b x ≫ b (rotate x) ≫ b (rotate (rotate x)) = 𝟙 _) ∧
      ∀ x, (P.tripleCone D t c q hq x).π.app i ≫ b x = P.scalarTripleMap q x (a x) ≫
        (P.tripleCone D t c q hq (rotate x)).π.app i := by
  obtain ⟨i, b, H⟩ := P.exists_actualAtlasTripleMaps_at_finiteStage D t c q hq hc a ha
  let s := t.app i
  let L (x : Three (J := J)) := P.scalarTripleMap q x (a x)
  have hb (x : Three (J := J)) :
      b x ≫ pullback.fst s (P.tripleBaseAt (rotate x)) = pullback.fst s (P.tripleBaseAt x) :=
    (H x).1
  have hRead (x : Three (J := J)) :
      (P.tripleCone D t c q hq x).π.app i ≫ b x =
        L x ≫ (P.tripleCone D t c q hq (rotate x)).π.app i := (H x).2
  let Overlap (x : Three (J := J)) := P.overlapBase x.2.1 x.1
  let K (x : Three (J := J)) := P.tripleCone D t c q hq x
  have originalFactor (x : Three (J := J)) :
      L x ≫ P.scalarTripleSecond q (rotate x) =
        P.scalarTripleFirst q x ≫ (P.baseChange q).transition x.1 x.2.1 :=
    scalarTripleMap_factor x (a x) (hFac x)
  have comparisonFactor (x : Three (J := J)) :
      (K x).π.app i ≫ (b x ≫ P.scalarTripleSecond s (rotate x)) =
        (K x).π.app i ≫ (P.scalarTripleFirst s x ≫ (P.baseChange s).transition x.1 x.2.1) := by
    calc
      _ = L x ≫ P.scalarTripleSecond q (rotate x) ≫ (C D t c q hq (Overlap x)).π.app i := by
        rw [← Category.assoc, hRead, Category.assoc, P.naturalSecond D t c q hq i]
      _ = (P.scalarTripleFirst q x ≫ (P.baseChange q).transition x.1 x.2.1) ≫
          (C D t c q hq (Overlap x)).π.app i := by rw [← Category.assoc, originalFactor]
      _ = _ := by
        rw [Category.assoc, ← P.naturalTransition D t c q hq i, ← Category.assoc,
          ← P.naturalFirst D t c q hq i, Category.assoc]
  have comparisonCocycle (x : Three (J := J)) :
      (K x).π.app i ≫ (b x ≫ b (rotate x) ≫ b (rotate (rotate x))) =
        (K x).π.app i ≫ 𝟙 _ := by
    calc
      _ = (L x ≫ L (rotate x) ≫ L (rotate (rotate x))) ≫ (K x).π.app i := by
        rw [reassoc_of% hRead x, reassoc_of% hRead (rotate x), hRead (rotate (rotate x))]
        simp only [Category.assoc]
        rfl
      _ = _ := by rw [show L x ≫ L (rotate x) ≫ L (rotate (rotate x)) = 𝟙 _ from
          scalarTripleMap_cocycle a hCocycle x, Category.id_comp, Category.comp_id]
  let E := Three (J := J) ⊕ Three (J := J)
  let src : E → Scheme.{0} := Sum.elim P.tripleAt P.tripleAt
  let dst : E → Scheme.{0} := Sum.elim (fun x ↦ P.overlap x.2.1 x.1) P.tripleAt
  let p : ∀ e, src e ⟶ S := fun e ↦ match e with
    | .inl x => P.tripleBaseAt x
    | .inr x => P.tripleBaseAt x
  let r : ∀ e, dst e ⟶ S := fun e ↦ match e with
    | .inl x => Overlap x
    | .inr x => P.tripleBaseAt x
  let F : ∀ e, pullback s (p e) ⟶ pullback s (r e) := fun e ↦ match e with
    | .inl x => b x ≫ P.scalarTripleSecond s (rotate x)
    | .inr x => b x ≫ b (rotate x) ≫ b (rotate (rotate x))
  let G : ∀ e, pullback s (p e) ⟶ pullback s (r e) := fun e ↦ match e with
    | .inl x => P.scalarTripleFirst s x ≫ (P.baseChange s).transition x.1 x.2.1
    | .inr _ => 𝟙 _
  have hF (e : E) : F e ≫ pullback.fst s (r e) = pullback.fst s (p e) := by
    cases e with
    | inl x => change (b x ≫ P.scalarTripleSecond s (rotate x)) ≫ _ = _
               rw [Category.assoc, actualScalarChartMap_fst, hb]
    | inr x =>
      change (b x ≫ b (rotate x) ≫ b (rotate (rotate x))) ≫
          pullback.fst s (P.tripleBaseAt x) = pullback.fst s (P.tripleBaseAt x)
      rw [Category.assoc, Category.assoc, hb (rotate (rotate x)), hb (rotate x), hb x]
  have hG (e : E) : G e ≫ pullback.fst s (r e) = pullback.fst s (p e) := by
    cases e with
    | inl x =>
      change (P.scalarTripleFirst s x ≫ (P.baseChange s).transition x.1 x.2.1) ≫
        (P.baseChange s).overlapBase x.2.1 x.1 = pullback.fst s (P.tripleBaseAt x)
      rw [Category.assoc, (P.baseChange s).transition_ground]
      exact actualScalarChartMap_fst _ _ _ _ _
    | inr _ => exact Category.id_comp _
  have hComp (e : E) : (C D t c q hq (p e)).π.app i ≫ F e =
      (C D t c q hq (p e)).π.app i ≫ G e := by
    cases e with
    | inl x => exact comparisonFactor x
    | inr x => exact comparisonCocycle x
  have _ (e : E) : QuasiCompact (p e) := by cases e <;> exact inferInstanceAs (QuasiCompact _)
  have _ (e : E) : LocallyOfFiniteType (r e) := by
    cases e with
    | inl x => exact inferInstanceAs (LocallyOfFiniteType (P.overlapBase x.2.1 x.1))
    | inr x => exact inferInstanceAs (LocallyOfFiniteType (P.tripleBaseAt x))
  obtain ⟨j, u, he⟩ := exists_finiteActualBaseChangedOverlapMapEqualities_at_finiteStage
    D t c q hq hc p r i F G hF hG hComp
  let b' (x : Three (J := J)) := actualBaseChangedOverlapMap_refine D t
    (P.tripleBaseAt x) (P.tripleBaseAt (rotate x)) u (b x) (hb x)
  refine ⟨j, b', ?_, ?_, ?_⟩
  · intro x
    have h := he (Sum.inl x)
    change actualBaseChangedOverlapMap_refine D t _ _ u
      (b x ≫ P.scalarTripleSecond s (rotate x)) _ =
      actualBaseChangedOverlapMap_refine D t _ _ u
        (P.scalarTripleFirst s x ≫ (P.baseChange s).transition x.1 x.2.1) _ at h
    dsimp only [baseChange, s] at h
    rw [actualBaseChangedOverlapMap_refine_comp D t _ _ u _ _ _ (hb x)
        (actualScalarChartMap_fst _ _ _ _ _),
      actualBaseChangedOverlapMap_refine_comp D t _ _ u _ _ _
        (actualScalarChartMap_fst _ _ _ _ _) (actualScalarChartMap_fst _ _ _ _ _),
      actualBaseChangedOverlapMap_refine_scalarChartMap,
      actualBaseChangedOverlapMap_refine_scalarChartMap,
      actualBaseChangedOverlapMap_refine_scalarChartMap] at h
    exact h
  · intro x
    have h := he (Sum.inr x)
    change actualBaseChangedOverlapMap_refine D t _ _ u
      (b x ≫ b (rotate x) ≫ b (rotate (rotate x))) _ =
      actualBaseChangedOverlapMap_refine D t _ _ u (𝟙 _) _ at h
    rw [actualBaseChangedOverlapMap_refine_comp D t _ _ u _ _ _ (hb x)
        (by rw [Category.assoc, hb, hb]),
      actualBaseChangedOverlapMap_refine_comp D t _ _ u _ _ _ (hb (rotate x))
        (hb (rotate (rotate x))), actualBaseChangedOverlapMap_refine_id] at h
    exact h
  · intro x
    exact actualBaseChangedOverlapMap_refine_comparison D t _ _ c q hq u (b x) (hb x)
      (L x) (P.scalarTripleMap_ground q x (a x) (ha x)) (hRead x)

end ActualAtlasSpans
end WP.AlgebraicGeometry.MarkedCurves
