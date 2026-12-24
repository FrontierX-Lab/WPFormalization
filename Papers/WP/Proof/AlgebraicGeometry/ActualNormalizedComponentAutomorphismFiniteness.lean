import Papers.WP.Proof.AlgebraicGeometry.ActualReducedCurveComponentNormalizationCoproduct
import Papers.WP.Proof.AlgebraicGeometry.ActualSchematicImageDominance
import Papers.WP.Proof.AlgebraicGeometry.MarkedStableFamilies
import Mathlib.Data.Fintype.Perm

/-! A finite collection of allowable normalized component arrows detects
automorphisms of the original nodal scheme. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

namespace WP.AlgebraicGeometry.MarkedCurves

private theorem finiteMarkedTransport {S X Y : Scheme.{0}} {n : ℕ}
    (p : X ⟶ S) (q : Y ⟶ S) (s : Fin n → (S ⟶ X)) (t : Fin n → (S ⟶ Y))
    [Finite (MarkedFamilyIso p p s s)] : Finite (MarkedFamilyIso p q s t) := by
  classical
  by_cases h : Nonempty (MarkedFamilyIso p q s t)
  · let c := Classical.choice h
    refine Finite.of_injective (fun a : MarkedFamilyIso p q s t => a.trans c.symm) ?_
    intro a b hab
    have he := congrArg
      (fun d : MarkedFamilyIso p p s s => d.iso.hom ≫ c.iso.hom) hab
    apply MarkedFamilyIso.ext_iso
    apply Iso.ext
    simpa only [MarkedFamilyIso.trans, MarkedFamilyIso.symm, Iso.trans_hom, Iso.symm_hom,
      Category.assoc, Iso.inv_hom_id, Category.comp_id] using he
  · let : IsEmpty (MarkedFamilyIso p q s t) := not_nonempty_iff.mp h
    infer_instance

variable {ι : Type} {S X : Scheme.{0}} (C : ι → Scheme.{0}) (ν : ∀ i, C i ⟶ X)
  (q : X ⟶ S) (r : ι → ℕ) (m : ∀ i, Fin (r i) → (S ⟶ C i))

/-- An allowed arrow of components carries a finite reindexing of their special
points and a marked isomorphism with that reindexing. -/
abbrev ActualNormalizedComponentTransport (i : ι) : Type :=
  Σ j : ι, Σ e : Fin (r i) ≃ Fin (r j),
    MarkedFamilyIso (ν i ≫ q) (ν j ≫ q) (m i) (fun a => m j (e a))

/-- When the normalization component lifts preserve their finite sets of special
points, finiteness of the individual marked component automorphisms implies
finiteness of the original automorphisms. -/
theorem finiteMarkedFamilyIso_of_normalizedComponentTransports [Finite ι] [IsReduced X]
    [IsSeparated q] [Surjective (Sigma.desc ν)] {n : ℕ} (s : Fin n → (S ⟶ X))
    (hFinite : ∀ i, Finite (MarkedFamilyIso (ν i ≫ q) (ν i ≫ q) (m i) (m i)))
    (hLift : ∀ (a : MarkedFamilyIso q q s s) (i : ι),
      ∃ b : ActualNormalizedComponentTransport C ν q r m i,
        ν i ≫ a.iso.hom = b.2.2.iso.hom ≫ ν b.1) :
    Finite (MarkedFamilyIso q q s s) := by
  classical
  let _ (i : ι) : Finite (ActualNormalizedComponentTransport C ν q r m i) := by
    let _ (j : ι) (e : Fin (r i) ≃ Fin (r j)) :
        Finite (MarkedFamilyIso (ν i ≫ q) (ν j ≫ q) (m i) (fun a => m j (e a))) :=
      @finiteMarkedTransport _ _ _ _ _ _ _ _ (hFinite i)
    infer_instance
  let b (a : MarkedFamilyIso q q s s) (i : ι) := (hLift a i).choose
  refine Finite.of_injective b ?_
  intro a d h
  have hSame (i : ι) : ν i ≫ a.iso.hom = ν i ≫ d.iso.hom := by
    have h₁ := (hLift a i).choose_spec
    have h₂ := (hLift d i).choose_spec
    change ν i ≫ a.iso.hom = (b a i).2.2.iso.hom ≫ ν (b a i).1 at h₁
    change ν i ≫ d.iso.hom = (b d i).2.2.iso.hom ≫ ν (b d i).1 at h₂
    rw [congrFun h i] at h₁
    exact h₁.trans h₂.symm
  have hDesc : Sigma.desc ν ≫ a.iso.hom = Sigma.desc ν ≫ d.iso.hom := by
    apply Sigma.hom_ext
    intro i
    rw [Sigma.ι_comp_desc_assoc, Sigma.ι_comp_desc_assoc]
    exact hSame i
  let : IsSchemeTheoreticallyDominant (Sigma.desc ν) :=
    IsSchemeTheoreticallyDominant.of_isDominant _
  apply MarkedFamilyIso.ext_iso
  apply Iso.ext
  exact actual_eq_of_schemeTheoreticallyDominant_over_isSeparated
    (Sigma.desc ν) q a.iso.hom d.iso.hom (a.hom_over.trans d.hom_over.symm) hDesc

section Original

variable {K : Type} [Field K] [CharZero K] [IsReduced X]
  {d : ℕ} (e : Fin (d + 1) ≃ IrreducibleComponent X)

private abbrev component (i : Fin (d + 1)) :=
  actualIntegralSchemeNormalization (actualReducedCurveComponent (e i))

private abbrev componentMap (i : Fin (d + 1)) : component e i ⟶ X :=
  actualIntegralSchemeNormalizationMap (actualReducedCurveComponent (e i)) ≫
    actualReducedCurveComponentι (e i)

local notation "N" => component e
local notation "v" => componentMap e

/-- The component finiteness comparison applies to the literal normalized
components of the original curve, over the same field and projection. -/
theorem finiteMarkedFamilyIso_of_originalNormalization
    (p : X ⟶ Spec (CommRingCat.of K)) [IsSeparated p] [LocallyOfFiniteType p]
    {n : ℕ} (s : Fin n → (Spec (CommRingCat.of K) ⟶ X))
    (k : Fin (d + 1) → ℕ) (a : ∀ i, Fin (k i) → (Spec (CommRingCat.of K) ⟶ N i))
    (hFin : ∀ i, Finite (MarkedFamilyIso (v i ≫ p) (v i ≫ p) (a i) (a i)))
    (hLift : ∀ (f : MarkedFamilyIso p p s s) (i : Fin (d + 1)),
      ∃ b : ActualNormalizedComponentTransport N v p k a i,
        v i ≫ f.iso.hom = b.2.2.iso.hom ≫ v b.1) :
    Finite (MarkedFamilyIso p p s s) := by
  let : Surjective (Sigma.desc v) := actualReducedCurveComponentNormalizationMap_surjective e p
  exact finiteMarkedFamilyIso_of_normalizedComponentTransports N v p k a s hFin hLift

end Original

end WP.AlgebraicGeometry.MarkedCurves
