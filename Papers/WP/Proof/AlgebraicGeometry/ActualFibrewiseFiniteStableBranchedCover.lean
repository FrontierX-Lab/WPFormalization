import Papers.WP.Proof.AlgebraicGeometry.ActualBranchModelFibre

/-! The actual integral projection is a finite cover on every field fibre. -/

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
theorem fibrewise_finite_stable (F : StableMarkedCurveFamily (k) g n) :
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
      i.ker = ⊥ ∧ IsReduced N ∧ IsIntegralHom j ∧ Surjective j ∧
      Flat (j ≫ T.prestable.projection) ∧ IsSeparated (j ≫ T.prestable.projection) ∧
      UniversallyClosed (j ≫ T.prestable.projection) ∧
      GeometricallyReduced (j ≫ T.prestable.projection) ∧
      (∃ d : ℕ, ∀ (E : Type) [Field E] (w : Spec (CommRingCat.of E) ⟶ T.prestable.curve),
        Finite ↥(pullback j w) ∧ Nat.card ↥(pullback j w) ≤ d) ∧
      (∀ (E : Type) [Field E] (w : Spec (CommRingCat.of E) ⟶ V),
        IsFinite (induced j T.prestable.projection w) ∧
        IsProper (pullback.snd (j ≫ T.prestable.projection) w)) ∧
      (Pairwise fun l s => Disjoint (Set.range (t l)) (Set.range (t s))) ∧
      ∀ l, t l ≫ j ≫ T.prestable.projection = 𝟙 _ ∧
        η ≫ t l = F.prestable.marks l ≫ i ∧ t l ≫ j = T.prestable.marks (a l) ∧
        F.prestable.marks l ≫ f = B.marks (a l) := by
  obtain ⟨B, T, f, u, N, i, j, t, a, hfin, hfl, hsur, het, hsm, hinj, hf, hu, hT, hc, hu',
    he, hg, hk, hr, hj, hs, hflat, hsep, hcl, hgr, hd, hdj, hm⟩ := bounded_stable (R := R) F
  let : IsIntegral (projectiveLine K) :=
    WP.Geometry.ProjectiveLineGeometry.projectiveLine_integral K
  let : IsProper T.prestable.projection := T.prestable.proper
  let : Flat T.prestable.projection := T.prestable.flat
  let : QuasiCompact i := MorphismProperty.of_isPullback hg.flip
    (show QuasiCompact (η) from inferInstance)
  exact ⟨B, T, f, u, N, i, j, t, a, hfin, hfl, hsur, het, hsm, hinj, hf, hu, hT, hc, hu',
    he, hg, hk, hr, hj, hs, hflat, hsep, hcl, hgr, hd,
    fun _ _ w => finite_model_fibre hu hc f i j he hk w, hdj, hm⟩


end WP.AlgebraicGeometry.MarkedCurves.IntegralCover
