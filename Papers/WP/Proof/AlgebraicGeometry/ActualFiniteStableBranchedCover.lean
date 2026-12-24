import Papers.WP.Proof.AlgebraicGeometry.ActualBranchProperExtension

/-! A flat proper finitely presented model of the marked branched cover, finite over the tree. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Prestable WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry.MarkedCurves.IntegralCover

variable {R K : Type} [CommRing R] [IsDomain R] [ValuationRing R] [Field K]
    [Algebra R K] [IsFractionRing R K] {X Y D N : Scheme.{0}}

local notation "V" => Spec (CommRingCat.of R)
local notation "k" => Spec (CommRingCat.of K)
local notation "η" => Spec.algebraMap R K


variable [IsAlgClosed K]

open WP.Geometry.NonzeroProjectiveLine WP.Geometry.ProjectiveNodeComponents
open WP.Geometry.ProjectiveLineSpecialPoints StableBranchCover

local notation "L" => projectiveLine K
local notation "π" => lineStructureMorphism K

variable [Algebra ℂ R] [CharZero K] {g n : ℕ}

set_option maxHeartbeats 2000000 in
-- Keep the generic boundary, all its labels, and the sections on the integral extension.
theorem finite_stable (F : StableMarkedCurveFamily (k) g n) :
    let _ := F.prestable.lfp
    ∃ (B : Boundary K) (T : StableMarkedCurveFamily (V) 0 B.size)
      (f : F.prestable.curve ⟶ L) (u : (L) ⟶ T.prestable.curve)
      (N : Scheme.{0}) (i : F.prestable.curve ⟶ N) (j : N ⟶ T.prestable.curve)
      (t : Fin n → (V ⟶ N)) (a : Fin n ↪ Fin B.size),
      IsFinite f ∧ Flat f ∧ Surjective f ∧ Etale (f ∣_ B.complement) ∧
      f ⁻¹ᵁ B.complement ≤ F.prestable.projection.smoothLocus ∧
      Set.InjOn f ((F.prestable.projection.smoothLocus : Set F.prestable.curve)ᶜ ∪
        Set.range (fun i => F.prestable.marks i (IsLocalRing.closedPoint K))) ∧
      f ≫ π = F.prestable.projection ∧
      IsPullback u (π) T.prestable.projection (η) ∧
      IsIntegral T.prestable.curve ∧ SepTree.Charts T.prestable.projection ∧
      (∀ l, B.marks l ≫ u = η ≫ T.prestable.marks l) ∧
      i ≫ j = f ≫ u ∧ IsPullback i F.prestable.projection (j ≫ T.prestable.projection) (η) ∧
      i.ker = ⊥ ∧ IsReduced N ∧ IsFinite j ∧ Surjective j ∧ GeneralizingMap j ∧
      Flat (j ≫ T.prestable.projection) ∧ IsProper (j ≫ T.prestable.projection) ∧
      LocallyOfFinitePresentation (j ≫ T.prestable.projection) ∧
      GeometricallyReduced (j ≫ T.prestable.projection) ∧
      (∃ d : ℕ, ∀ (E : Type) [Field E] (w : Spec (CommRingCat.of E) ⟶ T.prestable.curve),
        Finite ↥(pullback j w) ∧ Nat.card ↥(pullback j w) ≤ d) ∧
      (Pairwise fun l s => Disjoint (Set.range (t l)) (Set.range (t s))) ∧
      ∀ l, t l ≫ j ≫ T.prestable.projection = 𝟙 _ ∧
        η ≫ t l = F.prestable.marks l ≫ i ∧ t l ≫ j = T.prestable.marks (a l) ∧
        F.prestable.marks l ≫ f = B.marks (a l) := by
  let : Flat F.prestable.projection := F.prestable.flat
  let : GeometricallyReduced F.prestable.projection := F.prestable.reduced
  let : IsReduced F.prestable.curve :=
    GeometricallyReduced.isReduced_of_flat_of_isLocallyNoetherian F.prestable.projection
  obtain ⟨f, B, a, hf, hfin, hfl, hsur, het, hsm, hinj, ha⟩ := labelled_cover F
  let y := (η) ≫ Spec.algebraMap ℂ R
  obtain ⟨T, u, hu, hT, hc, _, hu'⟩ := normal_extension R B y
  let : IsProper T.prestable.projection := T.prestable.proper
  let : Flat T.prestable.projection := T.prestable.flat
  let : IsIntegral (projectiveLine K) :=
    WP.Geometry.ProjectiveLineGeometry.projectiveLine_integral K
  let : IsProper (π) := MorphismProperty.of_isPullback hu T.prestable.proper
  obtain ⟨N, i, j, he, hg, hk, hr, hgr, hj, hs, hflat, hpr, hl, ht⟩ :=
    extend_finite T.prestable.projection (π) u hu hc f F.prestable.projection hf
      F.prestable.marks F.prestable.section_eq
  let : QuasiCompact i := MorphismProperty.of_isPullback hg.flip
    (show QuasiCompact (η) from inferInstance)
  have : IsAffineHom u := MorphismProperty.of_isPullback hu.flip
    (show IsAffineHom (η) by infer_instance)
  have : Flat u := MorphismProperty.of_isPullback hu.flip fraction_flat
  have : Flat (i ≫ j) := by rw [he]; infer_instance
  have : IsAffineHom (i ≫ j) := by rw [he]; infer_instance
  have hgen := cover_generalizing i j hk (fun U hU _ => target_normal hc U hU)
  have hd := degree_bound hu hc f i j he hk
  obtain ⟨t, ht, ht'⟩ := ht.exists
  have him (l : Fin n) : t l ≫ j = T.prestable.marks (a l) := by
    apply mark_image T.prestable.projection ((η) ≫ T.prestable.marks (a l)) _
    · rw [← Category.assoc, ht, Category.assoc, he, ← Category.assoc, ha]
      exact hu' _
    · rfl
    · rw [Category.assoc, ht']
    · exact T.prestable.section_eq _
    rw [Category.assoc, T.prestable.section_eq, Category.comp_id]
  refine ⟨B, T, f, u, N, i, j, t, a, hfin, hfl, hsur, het, hsm, hinj, hf, hu, hT, hc, hu',
    he, hg, hk, hr, hj, hs, hgen, hflat, hpr, hl, hgr, hd, ?_,
    fun l => ⟨ht' l, ht l, him l, ha l⟩⟩
  intro l s hne
  apply Set.disjoint_left.mpr
  rintro _ ⟨x, rfl⟩ ⟨y, hy⟩
  have hx : j (t l x) ∈ Set.range (T.prestable.marks (a l)) :=
    ⟨x, by rw [← him]; rfl⟩
  exact Set.disjoint_left.mp (T.prestable.disjoint (a.injective.ne hne)) hx
    ⟨y, by rw [← him, ← hy]; rfl⟩

end WP.AlgebraicGeometry.MarkedCurves.IntegralCover
