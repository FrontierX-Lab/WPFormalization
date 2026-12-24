import Papers.WP.Proof.AlgebraicGeometry.ActualIntegralCoverModel

/-! Extend a stable curve's finite projection over its marked branch model. -/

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

open WP.Geometry.NonzeroProjectiveLine WP.Geometry.ProjectiveNodeComponents
open WP.Geometry.ProjectiveLineSpecialPoints StableBranchCover

local notation "L" => projectiveLine K
local notation "π" => lineStructureMorphism K

theorem label [IsAlgClosed K] (B : Boundary K) (x : k ⟶ L) (hx : x ≫ π = 𝟙 _)
    (hm : x (IsLocalRing.closedPoint K) ∉ B.complement) :
    ∃ l, x = B.marks l := by
  let : IsProper π := WP.Geometry.ProjectiveLineRigidity.lineStructure_proper K
  have h : x (IsLocalRing.closedPoint K) ∈ (B.complement : Set L)ᶜ := hm
  rw [B.support] at h
  obtain ⟨l, hl⟩ := h
  exact ⟨l, ext_of_apply_closedPoint_eq π hx (B.ground l) hl.symm⟩

theorem mark_image (p : D ⟶ V) [IsProper p] (x : k ⟶ D) (hx : x ≫ p = η)
    (w t : V ⟶ D) (hw : η ≫ w = x) (ht : η ≫ t = x)
    (hw' : w ≫ p = 𝟙 _) (ht' : t ≫ p = 𝟙 _) : w = t :=
  (extend_section p x hx).unique ⟨hw, hw'⟩ ⟨ht, ht'⟩

variable [Algebra ℂ R] [IsAlgClosed K] [CharZero K] {g n : ℕ}

set_option maxHeartbeats 1700000 in
-- Keep the generic boundary, all its labels, and the sections on the integral extension.
theorem stable (F : StableMarkedCurveFamily (k) g n) :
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
  obtain ⟨N, i, j, he, hg, hk, hr, hj, hs, hflat, hsep, hcl, ht⟩ :=
    extend T.prestable.projection (π) u hu f F.prestable.projection hf
      F.prestable.marks F.prestable.section_eq
  obtain ⟨t, ht, ht'⟩ := ht.exists
  have hm (l : Fin n) : ∃ b, F.prestable.marks l ≫ f = B.marks b :=
    label B _ (by rw [Category.assoc, hf, F.prestable.section_eq]) (hmarks l _)
  choose a ha using hm
  refine ⟨B, T, f, u, N, i, j, t, a, hfin, hfl, hsur, het, hsm, hf, hu, hu', he, hg, hk,
    hr, hj, hs, hflat, hsep, hcl, fun l => ⟨ht l, ?_, ha l⟩⟩
  apply mark_image T.prestable.projection ((η) ≫ T.prestable.marks (a l)) _
  · rw [← Category.assoc, ht, Category.assoc, he, ← Category.assoc, ha]
    exact hu' _
  · rfl
  · rw [Category.assoc, ht']
  · exact T.prestable.section_eq _
  rw [Category.assoc, T.prestable.section_eq, Category.comp_id]

end WP.AlgebraicGeometry.MarkedCurves.IntegralCover
