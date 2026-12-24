import Papers.WP.Proof.AlgebraicGeometry.ActualForgetOneExceptional

/-! Exact decomposition of normalized special-point counts for an arbitrary
selection of marks into conductor branches and retained smooth marks. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open WP.Geometry.Prestable WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry.MarkedCurves

variable {K : Type} [Field K] [CharZero K] [IsAlgClosed K] {g m n p : ℕ}
    (F : StableMarkedCurveFamily (Spec (CommRingCat.of K)) g m)
    (e : Fin (n + 1) ≃ IrreducibleComponent F.prestable.curve)
    (k : Fin m) (j : Fin (n + 1))

private abbrev X := F.prestable.curve
private abbrev q := F.prestable.projection
private abbrev s := F.prestable.marks
private abbrev z := IsLocalRing.closedPoint K
private abbrev ν := actualIntegralSchemeNormalizationMap (actualReducedCurveComponent (e j))
private abbrev i := actualReducedCurveComponentι (e j)
private abbrev r := ν F e j ≫ i F e j ≫ q F

variable [IsProper (q F)] [IsReduced (X F)] [IsNoetherian (X F)]

private abbrev N := actualIntegralSchemeNormalization (actualReducedCurveComponent (e j))
private abbrev μ := Sigma.ι (fun l => actualIntegralSchemeNormalization
  (actualReducedCurveComponent (e l))) j ≫ actualReducedCurveComponentNormalizationMap e
private abbrev f := (actualGenericStalkCoproductMap (X F)).fromNormalization
private abbrev π := actualNormalizationComponentι (q F) e j
private abbrev emptyMarks : Fin 0 → (Spec (CommRingCat.of K) ⟶ X F) := Fin.elim0
private abbrev C := originalNormalizedSpecialPoints (q F) e (emptyMarks F) j

omit [CharZero K] [IsAlgClosed K] [IsProper (q F)] [IsReduced (X F)]
    [AlgebraicGeometry.IsNoetherian (X F)] in
private theorem hμ : μ F e j = ν F e j ≫ i F e j := Sigma.ι_comp_desc _ _

omit [CharZero K] [IsAlgClosed K] [IsProper (q F)] [IsReduced (X F)]
    [AlgebraicGeometry.IsNoetherian (X F)] in
private theorem ground : μ F e j ≫ q F = r F e j := by
  rw [hμ]
  exact Category.assoc _ _ _

omit [CharZero K] [IsAlgClosed K] [IsProper (q F)] [IsReduced (X F)]
    [AlgebraicGeometry.IsNoetherian (X F)] in
private theorem in_component {u : Spec (CommRingCat.of K) ⟶ N F e j}
    (hu : u ≫ μ F e j = s F k) : s F k z ∈ (e j).val := by
  have hi : Set.range (i F e j) = (e j).val := by
    rw [i, actualReducedCurveComponentι, Scheme.IdealSheafData.range_subschemeι]
    rfl
  rw [← hi, ← hu, hμ]
  exact ⟨ν F e j (u z), rfl⟩

omit [IsReduced (X F)]
    [AlgebraicGeometry.IsNoetherian (X F)] in
private theorem off_singular {u : Spec (CommRingCat.of K) ⟶ N F e j}
    (hu : u ≫ μ F e j = s F k) : s F k z ∉ Set.range (actualNodalSingularι (q F)) := by
  rw [actualNodalSingularι_range]
  exact fun h => h (actualStableFieldMark_lift_on_normalizedComponent F k (e j)
    (in_component F e k j hu)).2

set_option maxHeartbeats 1600000 in
-- Compare two lifts of a smooth marking via the clopen summand and the smooth locus.
private theorem same_lift {u v : Spec (CommRingCat.of K) ⟶ N F e j}
    (hu : u ≫ μ F e j = s F k) (hv : v ≫ μ F e j = s F k) : u = v := by
  have hπ : π F e j ≫ f F = μ F e j :=
    (actualNormalizationComponentι_comp_normalization (q F) e j).trans (hμ F e j).symm
  let _ : IsFinite (ν F e j) := actualIntegralSchemeNormalizationMap_finite (i F e j ≫ q F)
  let _ : LocallyOfFiniteType (r F e j) :=
    inferInstanceAs (LocallyOfFiniteType (ν F e j ≫ i F e j ≫ q F))
  have hu₀ : u ≫ r F e j = 𝟙 _ := by
    rw [← ground, ← Category.assoc, hu]
    exact F.prestable.section_eq k
  have hv₀ : v ≫ r F e j = 𝟙 _ := by
    rw [← ground, ← Category.assoc, hv]
    exact F.prestable.section_eq k
  apply ext_of_apply_closedPoint_eq (r F e j) hu₀ hv₀
  apply (π F e j).isOpenEmbedding.injective
  apply actualGenericStalkNormalization_injOn_off_singular (q F)
  · change (π F e j ≫ f F) (u z) ∉ Set.range (actualNodalSingularι (q F))
    rw [hπ, ← Scheme.Hom.comp_apply, hu]
    exact off_singular F e k j hu
  · change (π F e j ≫ f F) (v z) ∉ Set.range (actualNodalSingularι (q F))
    rw [hπ, ← Scheme.Hom.comp_apply, hv]
    exact off_singular F e k j hv
  · change (π F e j ≫ f F) (u z) = (π F e j ≫ f F) (v z)
    rw [hπ, ← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, hu, hv]

set_option maxHeartbeats 1500000 in
-- Track the conductor pullback through the actual normalization comparison.
private theorem not_branch {u : Spec (CommRingCat.of K) ⟶ N F e j}
    (hu : u ≫ μ F e j = s F k) : u ∉ C F e j := by
  rintro ⟨_, ⟨a, ha⟩ | ⟨b, _⟩⟩
  · let w := actualNodalSingularι (q F)
    let v := actualReducedCurveComponentNormalizationMap e
    let t := Sigma.ι (fun l => actualIntegralSchemeNormalization
      (actualReducedCurveComponent (e l))) j
    let c := pullback.fst (f F) w ≫ (actualGenericStalkNormalization_componentsIso e (q F)).hom
    have hc : c ≫ v = pullback.snd (f F) w ≫ w := by
      rw [show c = _ ≫ _ from rfl, Category.assoc,
        actualGenericStalkNormalization_componentsIso_over,
        pullback.condition]
    have he : s F k = a ≫ pullback.snd (f F) w ≫ w := by
      rw [← hu, show μ F e j = t ≫ v from rfl, ← Category.assoc, show u ≫ t = a ≫ c from ha,
        Category.assoc, hc]
    apply off_singular F e k j hu
    rw [he]
    exact ⟨pullback.snd (f F) w (a z), rfl⟩
  · exact Fin.elim0 b

/-- The selected markings lying on this component of the original curve. -/
abbrev actualSelectedMarksOnComponent (l : Fin p ↪ Fin m) :=
  {a : Fin p // s F (l a) z ∈ (e j).val}

set_option maxHeartbeats 2000000 in
-- Jointly enumerate the special points by actual conductor branches and smooth sections.
/-- The normalized point count is the number of branches plus the number
of selected markings carried by this component. -/
theorem actualSelectedNormalizedSpecialPointCount (l : Fin p ↪ Fin m)
    (hNodal : AtWorstNodal (q F)) (hDim : topologicalKrullDim (X F) ≤ 1) :
    Nat.card (originalNormalizedSpecialPoints (q F) e (s F ∘ l) j) =
      Nat.card (C F e j) + Nat.card (actualSelectedMarksOnComponent F e j l) := by
  classical
  let M := actualSelectedMarksOnComponent F e j l
  have lift (a : M) : ∃ u : Spec (CommRingCat.of K) ⟶ N F e j,
      u ≫ μ F e j = s F (l a) := by
    rw [hμ]
    exact (actualStableFieldMark_lift_on_normalizedComponent F (l a) (e j) a.property).1
  choose t ht using lift
  have hti : Function.Injective t := by
    intro a b hab
    apply Subtype.ext
    apply l.injective
    by_contra hn
    have he : s F (l a) = s F (l b) := by rw [← ht, ← ht, hab]
    exact Set.disjoint_left.mp (F.prestable.disjoint hn)
      ⟨z, congrArg (fun u : Spec (CommRingCat.of K) ⟶ X F => u z) he⟩ ⟨z, rfl⟩
  have hd : Disjoint (C F e j) (Set.range t) := by
    rw [Set.disjoint_left]
    rintro _ h ⟨a, rfl⟩
    exact not_branch F e (l a) j (ht a) h
  have hset : originalNormalizedSpecialPoints (q F) e (s F ∘ l) j =
      C F e j ∪ Set.range t := by
    ext u
    constructor
    · rintro ⟨h, hw | ⟨a, ha⟩⟩
      · exact Or.inl ⟨h, Or.inl hw⟩
      · let b : M := ⟨a, in_component F e (l a) j ha⟩
        exact Or.inr ⟨b, same_lift F e (l a) j (ht b) ha⟩
    · rintro (⟨h, hw | ⟨a, _⟩⟩ | ⟨a, rfl⟩)
      · exact ⟨h, Or.inl hw⟩
      · exact Fin.elim0 a
      · refine ⟨?_, Or.inr ⟨a, ht a⟩⟩
        rw [← Category.assoc, ht]
        exact F.prestable.section_eq _
  have hs : ∀ a, emptyMarks F a ≫ q F = 𝟙 _ := fun a => Fin.elim0 a
  let _ : Finite ↥(actualNormalizedComponentSpecialDivisor (q F) e (emptyMarks F) j hs) :=
    actualNormalizedComponentSpecialDivisor_finite (q F) e _ j hs hNodal hDim
  have hc : (C F e j).Finite := Finite.of_equiv
    (actualNormalizedComponentSpecialDivisor (q F) e (emptyMarks F) j hs)
    (actualNormalizedComponentSpecialDivisor_pointEquiv (q F) e _ j hs hNodal hDim)
  rw [Nat.card_coe_set_eq, hset, Set.ncard_union_eq hd hc (Set.finite_range _),
    Set.ncard_range_of_injective hti, Nat.card_coe_set_eq]

end WP.AlgebraicGeometry.MarkedCurves
