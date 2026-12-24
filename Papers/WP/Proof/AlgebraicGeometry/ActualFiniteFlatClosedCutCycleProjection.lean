import Papers.WP.Proof.AlgebraicGeometry.ActualFiniteFlatFundamentalCycleProjection
import Papers.WP.Proof.AlgebraicGeometry.ActualCartierCutCycleCover

/-! A finite flat cover scales the entire ambient zero cycle of an actual
finite scheme-theoretic cut after proper pushforward. The cut may be nonreduced. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry

universe u v w
variable {K : Type u} [Field K] {X Y Z : Scheme.{u}}

/-- A nonempty finite flat cover of a connected locally Noetherian scheme
has a single positive rank, and every Cartesian base change has that rank. -/
theorem exists_actualFiniteFlatCover_positiveRank [IsLocallyNoetherian Y] [PreconnectedSpace Y]
    [Nonempty X] (f : X ⟶ Y) [IsFinite f] [Flat f] :
    ∃ d : ℕ, 0 < d ∧ (∀ y : Y, f.finrank y = d) ∧
      ∀ (T : Scheme.{u}) (q : T ⟶ Y) (t : T), (pullback.snd f q).finrank t = d := by
  have hLoc : IsLocallyConstant f.finrank := f.isLocallyConstant_finrank
  obtain ⟨x⟩ := (inferInstance : Nonempty X)
  let d := f.finrank (f x)
  have hd : 0 < d := f.one_le_finrank_map x
  have hconst (y : Y) : f.finrank y = d := hLoc.apply_eq_of_preconnectedSpace y (f x)
  exact ⟨d, hd, hconst, fun _ q t => (f.finrank_pullback_snd q t).trans (hconst (q t))⟩

private theorem actualFiniteCut_pullback_finite (i : Z ⟶ Y)
    (p : Y ⟶ Spec (CommRingCat.of K)) [IsFinite (i ≫ p)] (f : X ⟶ Y) [IsFinite f] :
    IsFinite (pullback.fst f i ≫ f ≫ p) := by
  let : IsFinite (pullback.snd f i) :=
    MorphismProperty.pullback_snd (P := @IsFinite) f i inferInstance
  rw [← Category.assoc, pullback.condition, Category.assoc]
  infer_instance

/-- For an actual finite closed subscheme of the target, pull back its
scheme-theoretic cut and then push its ambient cycle forward. The result
is the original ambient cycle multiplied by the cover's common rank. -/
theorem actualFiniteClosedSubschemeCycle_pullback_pushforward
    (i : Z ⟶ Y) [IsClosedImmersion i] (p : Y ⟶ Spec (CommRingCat.of K))
    [IsFinite (i ≫ p)] (f : X ⟶ Y) [IsFinite f] [Flat f]
    (d : ℕ) (hd : ∀ y : Y, f.finrank y = d) :
    letI : IsClosedImmersion (pullback.fst f i) :=
      MorphismProperty.pullback_fst (P := @IsClosedImmersion) f i inferInstance
    letI : IsFinite (pullback.fst f i ≫ f ≫ p) := actualFiniteCut_pullback_finite i p f
    actualProperCyclePushforward f
        (actualFiniteClosedSubschemeCycle (pullback.fst f i) (f ≫ p)) =
      (d : ℤ) • actualFiniteClosedSubschemeCycle i p := by
  let a := pullback.fst f i
  let b := pullback.snd f i
  let : IsClosedImmersion a :=
    MorphismProperty.pullback_fst (P := @IsClosedImmersion) f i inferInstance
  let : IsFinite b := MorphismProperty.pullback_snd (P := @IsFinite) f i inferInstance
  let : Flat b := MorphismProperty.pullback_snd (P := @Flat) f i inferInstance
  let : IsFinite (a ≫ f ≫ p) := actualFiniteCut_pullback_finite i p f
  let : IsFinite (b ≫ i ≫ p) := inferInstance
  have hSquare : a ≫ f = b ≫ i := pullback.condition
  have hGround : a ≫ f ≫ p = b ≫ i ≫ p := by
    rw [← Category.assoc, hSquare, Category.assoc]
  have hCycleEq (r s : pullback f i ⟶ Spec (CommRingCat.of K))
      [IsFinite r] [IsFinite s] (hrs : r = s) :
      actualFiniteSchemeFundamentalCycle r = actualFiniteSchemeFundamentalCycle s := by
    subst s
    rfl
  have hCover : actualProperCyclePushforward b (actualFiniteSchemeFundamentalCycle (b ≫ i ≫ p)) =
      (d : ℤ) • actualFiniteSchemeFundamentalCycle (i ≫ p) := by
    ext z
    rw [actualFiniteSchemeFundamentalCycle_finiteFlat_projection]
    have hr : b.finrank z = d := by
      change (pullback.snd f i).finrank z = d
      rw [Scheme.Hom.finrank_pullback_snd, hd]
    rw [hr]
    change _ = (d : ℤ) * actualFiniteSchemeFundamentalCycle (i ≫ p) z
    exact mul_comm _ _
  change actualProperCyclePushforward f
      (actualProperCyclePushforward a (actualFiniteSchemeFundamentalCycle (a ≫ f ≫ p))) =
        (d : ℤ) • actualProperCyclePushforward i (actualFiniteSchemeFundamentalCycle (i ≫ p))
  have hPush (r s : pullback f i ⟶ Y) [IsProper r] [IsProper s] (hrs : r = s) :
      actualProperCyclePushforward r = actualProperCyclePushforward s := by
    subst s
    rfl
  rw [actualProperCyclePushforward_comp, hPush _ _ hSquare, hCycleEq _ _ hGround,
    ← actualProperCyclePushforward_comp, hCover, map_zsmul]

private theorem actualFiniteSchemeCycle_iso_pushforward
    (p : Y ⟶ Spec (CommRingCat.of K)) [IsFinite p] (e : X ⟶ Y) [IsIso e] :
    actualProperCyclePushforward e (actualFiniteSchemeFundamentalCycle (e ≫ p)) =
      actualFiniteSchemeFundamentalCycle p := by
  ext y
  obtain ⟨x, rfl⟩ := e.homeomorph.surjective y
  have h := actualFiniteSchemeFundamentalCycle_open_restrict p e (e x)
  dsimp only at h
  rw [Function.locallyFinsuppWithin.restrict_eqOn (actualFiniteSchemeFundamentalCycle p)
    (Set.subset_univ (Set.range e)) ⟨x, rfl⟩] at h
  exact h

private theorem actualFiniteCut_cycle_iso {T : Scheme.{u}}
    (p : Y ⟶ Spec (CommRingCat.of K)) (i : Z ⟶ Y) [IsClosedImmersion i]
    [IsFinite (i ≫ p)] (j : T ⟶ Y) [IsClosedImmersion j] [IsFinite (j ≫ p)]
    (e : T ≅ Z) (h : e.hom ≫ i = j) :
    actualFiniteClosedSubschemeCycle j p = actualFiniteClosedSubschemeCycle i p := by
  subst j
  have hCycle : actualFiniteSchemeFundamentalCycle ((e.hom ≫ i) ≫ p) =
      actualFiniteSchemeFundamentalCycle (e.hom ≫ i ≫ p) := by
    ext z
    rfl
  unfold actualFiniteClosedSubschemeCycle
  rw [hCycle, ← actualProperCyclePushforward_comp, actualFiniteSchemeCycle_iso_pushforward]

private theorem actualBaseChangedCut_finite (I : Y.IdealSheafData)
    (p : Y ⟶ Spec (CommRingCat.of K)) [IsFinite (I.subschemeι ≫ p)]
    (f : X ⟶ Y) [IsFinite f] : IsFinite ((I.comap f).subschemeι ≫ f ≫ p) := by
  let : IsFinite (pullback.fst f I.subschemeι ≫ f ≫ p) :=
    actualFiniteCut_pullback_finite I.subschemeι p f
  rw [← I.comapIso_hom_fst f, Category.assoc]
  infer_instance

/-- The pushforward identity uses the actual subscheme of the comapped
ideal. Its comparison with the fibre product preserves the closed inclusion. -/
theorem actualIdealSheafCutCycle_comap_pushforward (I : Y.IdealSheafData)
    (p : Y ⟶ Spec (CommRingCat.of K)) [IsFinite (I.subschemeι ≫ p)]
    (f : X ⟶ Y) [IsFinite f] [Flat f] (d : ℕ) (hd : ∀ y : Y, f.finrank y = d) :
    letI : IsFinite ((I.comap f).subschemeι ≫ f ≫ p) := actualBaseChangedCut_finite I p f
    actualProperCyclePushforward f (actualFiniteClosedSubschemeCycle (I.comap f).subschemeι
      (f ≫ p)) = (d : ℤ) • actualFiniteClosedSubschemeCycle I.subschemeι p := by
  let a := pullback.fst f I.subschemeι
  let : IsClosedImmersion a :=
    MorphismProperty.pullback_fst (P := @IsClosedImmersion) f I.subschemeι inferInstance
  let : IsFinite (a ≫ f ≫ p) := actualFiniteCut_pullback_finite I.subschemeι p f
  let : IsFinite ((I.comap f).subschemeι ≫ f ≫ p) := actualBaseChangedCut_finite I p f
  rw [actualFiniteCut_cycle_iso (f ≫ p) a _ (I.comapIso f) (I.comapIso_hom_fst f)]
  exact actualFiniteClosedSubschemeCycle_pullback_pushforward I.subschemeι p f d hd

/-- Along an actual connected finite flat cover, the same positive degree
scales each coefficient of the scheme-theoretic inverse image of the cut. -/
theorem exists_actualIdealSheafCutCycle_comap_pushforward_positiveRank
    [IsLocallyNoetherian Y] [PreconnectedSpace Y] [Nonempty X] (I : Y.IdealSheafData)
    (p : Y ⟶ Spec (CommRingCat.of K)) [IsFinite (I.subschemeι ≫ p)]
    (f : X ⟶ Y) [IsFinite f] [Flat f] :
    letI : IsFinite ((I.comap f).subschemeι ≫ f ≫ p) := actualBaseChangedCut_finite I p f
    ∃ d : ℕ, 0 < d ∧ (∀ y : Y, f.finrank y = d) ∧
      actualProperCyclePushforward f
        (actualFiniteClosedSubschemeCycle (I.comap f).subschemeι (f ≫ p)) =
          (d : ℤ) • actualFiniteClosedSubschemeCycle I.subschemeι p := by
  obtain ⟨d, hd, hRank, _⟩ := exists_actualFiniteFlatCover_positiveRank f
  exact ⟨d, hd, hRank, actualIdealSheafCutCycle_comap_pushforward I p f d hRank⟩

/-- At an original cut point the cover coefficient is exactly the original
local Artin length multiplied by the finite flat cover rank. -/
theorem actualIdealSheafCutCycle_comap_closedPoint_coefficient (I : Y.IdealSheafData)
    (p : Y ⟶ Spec (CommRingCat.of K)) [IsFinite (I.subschemeι ≫ p)]
    (f : X ⟶ Y) [IsFinite f] [Flat f] (d : ℕ) (hd : ∀ y : Y, f.finrank y = d)
    (z : I.subscheme) :
    letI : IsFinite ((I.comap f).subschemeι ≫ f ≫ p) := actualBaseChangedCut_finite I p f
    actualProperCyclePushforward f
      (actualFiniteClosedSubschemeCycle (I.comap f).subschemeι (f ≫ p)) (I.subschemeι z) =
        (d : ℤ) * ((Module.length (I.subscheme.presheaf.stalk z)
          (I.subscheme.presheaf.stalk z)).toNat : ℤ) := by
  have h := congrArg (fun c : AlgebraicCycle Y ℤ => c (I.subschemeι z))
    (actualIdealSheafCutCycle_comap_pushforward I p f d hd)
  change _ = (d : ℤ) * actualFiniteClosedSubschemeCycle I.subschemeι p (I.subschemeι z) at h
  rw [actualFiniteClosedSubschemeCycle_apply, actualFiniteSchemeFundamentalCycle_apply] at h
  exact h

/-- The same equality reads each original closed point via its actual
affine Cartier quotient, independently of the charts used on the cover. -/
theorem actualCartierCutChartCycle_comap_pushforward_apply (I : Y.IdealSheafData)
    (p : Y ⟶ Spec (CommRingCat.of K)) [IsFinite (I.subschemeι ≫ p)]
    (f : X ⟶ Y) [IsFinite f] [Flat f] (d : ℕ) (hd : ∀ y : Y, f.finrank y = d)
    {ι : Type v} (U : ι → Y.affineOpens) (t : ∀ i, Γ(Y, U i))
    (ht : ∀ i, I.ideal (U i) = Ideal.span {t i}) (hU : ∀ y : Y, ∃ i, y ∈ (U i).1)
    {ι' : Type w} (V : ι' → X.affineOpens) (s : ∀ j, Γ(X, V j))
    (hs : ∀ j, (I.comap f).ideal (V j) = Ideal.span {s j}) (hV : ∀ x : X, ∃ j, x ∈ (V j).1)
    (y : Y) :
    letI : IsFinite ((I.comap f).subschemeι ≫ f ≫ p) := actualBaseChangedCut_finite I p f
    actualProperCyclePushforward f
        (actualCartierCutCycleFromCharts (I.comap f) (f ≫ p) V s hs hV) y =
      (d : ℤ) * actualCartierCutCycleFromCharts I p U t ht hU y := by
  let : IsFinite ((I.comap f).subschemeι ≫ f ≫ p) := actualBaseChangedCut_finite I p f
  rw [actualCartierCutCycleFromCharts_eq_pushforward,
    actualCartierCutCycleFromCharts_eq_pushforward]
  change _ = ((d : ℤ) • actualFiniteClosedSubschemeCycle I.subschemeι p) y
  exact congrArg (fun c : AlgebraicCycle Y ℤ => c y)
    (actualIdealSheafCutCycle_comap_pushforward I p f d hd)

/-- The degree on the original ground field scales by the same factor as
the actual scheme-theoretic cut cycle. -/
theorem actualIdealSheafCutCycle_comap_degree (I : Y.IdealSheafData)
    (p : Y ⟶ Spec (CommRingCat.of K)) [IsProper p] [IsFinite (I.subschemeι ≫ p)]
    (f : X ⟶ Y) [IsFinite f] [Flat f] (d : ℕ) (hd : ∀ y, f.finrank y = d) :
    letI : IsFinite ((I.comap f).subschemeι ≫ f ≫ p) := actualBaseChangedCut_finite I p f
    actualProperCycleDegree (f ≫ p)
        (actualFiniteClosedSubschemeCycle (I.comap f).subschemeι (f ≫ p)) =
      (d : ℤ) * actualProperCycleDegree p (actualFiniteClosedSubschemeCycle I.subschemeι p) := by
  let : IsFinite ((I.comap f).subschemeι ≫ f ≫ p) := actualBaseChangedCut_finite I p f
  rw [← actualProperCycleDegree_pushforward f p,
    actualIdealSheafCutCycle_comap_pushforward I p f d hd, map_zsmul, zsmul_eq_mul]
  simp

end WP.AlgebraicGeometry
