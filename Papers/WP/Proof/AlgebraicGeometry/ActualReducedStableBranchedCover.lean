import Papers.WP.Proof.AlgebraicGeometry.ActualIntegralCoverGeometricallyReduced

/-! A geometrically reduced, flat, universally closed integral model of the stable cover. -/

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

theorem extend_reduced {I : Type} [IsReduced X]
    (p : D ⟶ V) [IsProper p] [Flat p] (q : Y ⟶ k) (u : Y ⟶ D)
    (h : IsPullback u q p (η)) (f : X ⟶ Y) [IsIntegralHom f] [Surjective f]
    (π : X ⟶ k) [Flat π] (hf : f ≫ q = π)
    (x : I → (k ⟶ X)) (hx : ∀ i, x i ≫ π = 𝟙 _) :
    ∃ (N : Scheme.{0}) (i : X ⟶ N) (j : N ⟶ D),
      i ≫ j = f ≫ u ∧ IsPullback i π (j ≫ p) (η) ∧ i.ker = ⊥ ∧
      IsReduced N ∧ GeometricallyReduced (j ≫ p) ∧ IsIntegralHom j ∧ Surjective j ∧ Flat (j ≫ p) ∧
      IsSeparated (j ≫ p) ∧ UniversallyClosed (j ≫ p) ∧
      ∃! t : I → (V ⟶ N), (∀ l, η ≫ t l = x l ≫ i) ∧ (∀ l, t l ≫ j ≫ p = 𝟙 _) := by
  let : IsAffineHom u := MorphismProperty.of_isPullback h.flip
    (show IsAffineHom (η) by infer_instance)
  let F := f ≫ u
  have hF : F ≫ p = π ≫ η := by
    rw [show F = f ≫ u from rfl, Category.assoc, h.w, ← Category.assoc, hf]
  obtain ⟨hr, hi, hfl, hs, hc, hk, ht⟩ := model p F π hF x hx
  have hg := generic_fibre h f F rfl
  rw [hf] at hg
  exact ⟨F.normalization, F.toNormalization, F.fromNormalization,
    F.toNormalization_fromNormalization, hg, hk, hr, geometrically_reduced p F π hF, hi,
    onto h f _ _ F.toNormalization_fromNormalization, hfl, hs, hc, ht⟩


open WP.Geometry.NonzeroProjectiveLine WP.Geometry.ProjectiveNodeComponents
open WP.Geometry.ProjectiveLineSpecialPoints StableBranchCover

local notation "L" => projectiveLine K
local notation "π" => lineStructureMorphism K

variable [Algebra ℂ R] [CharZero K] {g n : ℕ}

set_option maxHeartbeats 1700000 in
-- Keep the generic boundary, all its labels, and the sections on the integral extension.
theorem stable_reduced (F : StableMarkedCurveFamily (k) g n) :
    let _ := F.prestable.lfp
    ∃ (B : Boundary K) (T : StableMarkedCurveFamily (V) 0 B.size)
      (f : F.prestable.curve ⟶ L) (u : (L) ⟶ T.prestable.curve)
      (N : Scheme.{0}) (i : F.prestable.curve ⟶ N) (j : N ⟶ T.prestable.curve)
      (t : Fin n → (V ⟶ N)) (a : Fin n → Fin B.size),
      IsFinite f ∧ Flat f ∧ Surjective f ∧ Etale (f ∣_ B.complement) ∧
      f ⁻¹ᵁ B.complement ≤ F.prestable.projection.smoothLocus ∧
      f ≫ π = F.prestable.projection ∧
      IsPullback u (π) T.prestable.projection (η) ∧
      (∀ l, B.marks l ≫ u = η ≫ T.prestable.marks l) ∧
      i ≫ j = f ≫ u ∧ IsPullback i F.prestable.projection (j ≫ T.prestable.projection) (η) ∧
      i.ker = ⊥ ∧ IsReduced N ∧ IsIntegralHom j ∧ Surjective j ∧
      Flat (j ≫ T.prestable.projection) ∧ IsSeparated (j ≫ T.prestable.projection) ∧
      UniversallyClosed (j ≫ T.prestable.projection) ∧
      GeometricallyReduced (j ≫ T.prestable.projection) ∧
      (∀ l s, a l ≠ a s → Disjoint (Set.range (t l)) (Set.range (t s))) ∧
      ∀ l, η ≫ t l = F.prestable.marks l ≫ i ∧ t l ≫ j = T.prestable.marks (a l) ∧
        F.prestable.marks l ≫ f = B.marks (a l) := by
  let : Flat F.prestable.projection := F.prestable.flat
  let : GeometricallyReduced F.prestable.projection := F.prestable.reduced
  let : IsReduced F.prestable.curve :=
    GeometricallyReduced.isReduced_of_flat_of_isLocallyNoetherian F.prestable.projection
  obtain ⟨f, B, hf, hfin, hfl, hsur, _, het, _, hsm, hmarks⟩ := stable_cover F
  let y := (η) ≫ Spec.algebraMap ℂ R
  obtain ⟨T, u, hu, hu'⟩ := B.stable_extension R y
  let : IsProper T.prestable.projection := T.prestable.proper
  let : Flat T.prestable.projection := T.prestable.flat
  obtain ⟨N, i, j, he, hg, hk, hr, hgr, hj, hs, hflat, hsep, hcl, ht⟩ :=
    extend_reduced T.prestable.projection (π) u hu f F.prestable.projection hf
      F.prestable.marks F.prestable.section_eq
  obtain ⟨t, ht, ht'⟩ := ht.exists
  have hm (l : Fin n) : ∃ b, F.prestable.marks l ≫ f = B.marks b :=
    label B _ (by rw [Category.assoc, hf, F.prestable.section_eq]) (hmarks l _)
  choose a ha using hm
  have him (l : Fin n) : t l ≫ j = T.prestable.marks (a l) := by
    apply mark_image T.prestable.projection ((η) ≫ T.prestable.marks (a l)) _
    · rw [← Category.assoc, ht, Category.assoc, he, ← Category.assoc, ha]
      exact hu' _
    · rfl
    · rw [Category.assoc, ht']
    · exact T.prestable.section_eq _
    rw [Category.assoc, T.prestable.section_eq, Category.comp_id]
  refine ⟨B, T, f, u, N, i, j, t, a, hfin, hfl, hsur, het, hsm, hf, hu, hu', he, hg, hk,
    hr, hj, hs, hflat, hsep, hcl, hgr, ?_, fun l => ⟨ht l, him l, ha l⟩⟩
  intro l s hne
  apply Set.disjoint_left.mpr
  rintro _ ⟨x, rfl⟩ ⟨y, hy⟩
  have hx : j (t l x) ∈ Set.range (T.prestable.marks (a l)) :=
    ⟨x, by rw [← him]; rfl⟩
  exact Set.disjoint_left.mp (T.prestable.disjoint hne) hx ⟨y, by rw [← him, ← hy]; rfl⟩

end WP.AlgebraicGeometry.MarkedCurves.IntegralCover
