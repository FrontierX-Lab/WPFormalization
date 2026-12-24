import Papers.WP.Proof.AlgebraicGeometry.ActualStableMarkedReducedDetection
import Mathlib.RingTheory.Filtration
import Mathlib.RingTheory.HopkinsLevitzki
import Mathlib.RingTheory.LocalProperties.Basic
import Mathlib.RingTheory.LocalRing.Quotient

/-! Local Artinian schemes detect equality of arrows on a locally Noetherian source.
This includes nilpotents of arbitrary order in the base of a marked family. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves

private theorem localZero {R : Type} [CommRing R] [IsNoetherianRing R] [IsLocalRing R]
    (x : R) (hx : ∀ (B : Type) [CommRing B] [IsLocalRing B] [IsArtinianRing B]
      (f : R →+* B), f x = 0) : x = 0 := by
  let m := IsLocalRing.maximalIdeal R
  have he : x ∈ ⨅ n : ℕ, m ^ n := by
    refine Ideal.mem_iInf.mpr fun n => ?_
    cases n with
    | zero => simp
    | succ n =>
      let I := m ^ (n + 1)
      let f := Ideal.Quotient.mk I
      have hi : I ≤ m := Ideal.pow_le_self (Nat.succ_ne_zero n)
      let _ : Nontrivial (R ⧸ I) :=
        Ideal.Quotient.nontrivial_iff.mpr
          (hi.trans_lt (IsLocalRing.maximalIdeal.isMaximal R).lt_top).ne
      let _ : IsLocalRing (R ⧸ I) :=
        IsLocalRing.of_surjective' f Ideal.Quotient.mk_surjective
      let _ : IsArtinianRing (R ⧸ I) := by
        apply (isArtinianRing_iff_isNilpotent_maximalIdeal _).mpr
        refine ⟨n + 1, ?_⟩
        rw [← IsLocalRing.map_maximalIdeal_of_surjective f Ideal.Quotient.mk_surjective,
          ← Ideal.map_pow f, Ideal.zero_eq_bot, Ideal.map_eq_bot_iff_le_ker, Ideal.mk_ker]
      exact (Ideal.Quotient.eq_zero_iff_mem).mp (hx _ f)
  rwa [Ideal.iInf_pow_eq_bot_of_isLocalRing _ (IsLocalRing.maximalIdeal.isMaximal R).ne_top,
    Ideal.mem_bot] at he

/-- Localize first, then use every infinitesimal neighbourhood of the closed point.
No assumption on the residue fields or their characteristic is necessary. -/
theorem actualNoetherianRing_zero_of_artinTests {A : Type} [CommRing A] [IsNoetherianRing A]
    (x : A) (hx : ∀ (B : Type) [CommRing B] [IsLocalRing B] [IsArtinianRing B]
      (f : A →+* B), f x = 0) : x = 0 := by
  apply eq_zero_of_localization
  intro J _
  exact localZero _ fun B _ _ _ f => hx B (f.comp (algebraMap A (Localization.AtPrime J)))

private theorem closedSplit {A : CommRingCat.{0}} [IsNoetherianRing A] {W : Scheme.{0}}
    (i : W ⟶ Spec A) [IsClosedImmersion i]
    (h : ∀ (B : Type) [CommRing B] [IsLocalRing B] [IsArtinianRing B]
      (t : Spec (CommRingCat.of B) ⟶ Spec A), ∃ v, v ≫ i = t) :
    ∃ s : Spec A ⟶ W, s ≫ i = 𝟙 _ := by
  obtain ⟨I, e, he⟩ := IsClosedImmersion.Spec_iff.mp (inferInstance : IsClosedImmersion i)
  have hI : I ≤ RingHom.ker (RingHom.id A) := by
    intro x hx
    change x = 0
    apply actualNoetherianRing_zero_of_artinTests
    intro B _ _ _ f
    obtain ⟨v, hv⟩ := h B (Spec.map (CommRingCat.ofHom f))
    obtain ⟨g, hg⟩ := Spec.map_surjective (v ≫ e.hom)
    rw [he, ← Category.assoc, ← hg, ← Spec.map_comp] at hv
    have H : g.hom (Ideal.Quotient.mk I x) = f x :=
      ConcreteCategory.congr_hom (Spec.map_injective hv) x
    rw [← H, Ideal.Quotient.eq_zero_iff_mem.mpr hx, map_zero]
  let l := CommRingCat.ofHom (Ideal.Quotient.lift I (RingHom.id A) hI)
  refine ⟨Spec.map l ≫ e.inv, ?_⟩
  rw [Category.assoc, he, Iso.inv_hom_id_assoc, ← Spec.map_comp, ← Spec.map_id]
  exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun _ => rfl))

private theorem affineExt {A : CommRingCat.{0}} [IsNoetherianRing A] {Y S : Scheme.{0}}
    (q : Y ⟶ S) [IsSeparated q] (a b : Spec A ⟶ Y) (he : a ≫ q = b ≫ q)
    (h : ∀ (B : Type) [CommRing B] [IsLocalRing B] [IsArtinianRing B]
      (t : Spec (CommRingCat.of B) ⟶ Spec A), t ≫ a = t ≫ b) : a = b := by
  let X' := Over.mk (a ≫ q)
  let Y' := Over.mk q
  let f : X' ⟶ Y' := Over.homMk a
  let g : X' ⟶ Y' := Over.homMk b he.symm
  let _ : IsSeparated Y'.hom := inferInstanceAs (IsSeparated q)
  let i := (equalizer.ι f g).left
  have H (B : Type) [CommRing B] [IsLocalRing B] [IsArtinianRing B]
      (t : Spec (CommRingCat.of B) ⟶ Spec A) : ∃ v, v ≫ i = t := by
    let u : Over.mk (t ≫ a ≫ q) ⟶ X' := Over.homMk t
    have hu : u ≫ f = u ≫ g := Over.OverMorphism.ext (h B t)
    exact ⟨(equalizer.lift u hu).left, congr($(equalizer.lift_ι u hu).left)⟩
  obtain ⟨w, hw⟩ := closedSplit (A := A) i H
  have hi : i ≫ a = i ≫ b := congr($(equalizer.condition f g).left)
  exact (Category.id_comp a).symm.trans ((congrArg (· ≫ a) hw.symm).trans (by
    rw [Category.assoc, hi, ← Category.assoc, hw, Category.id_comp]))

/-- Equality over all local Artinian tests suffices for separated relative morphisms
with locally Noetherian source, without requiring the source to be reduced. -/
theorem actualNoetherianHom_eq_of_artinPoints {X Y S : Scheme.{0}} [IsLocallyNoetherian X]
    (q : Y ⟶ S) [IsSeparated q] (a b : X ⟶ Y) (he : a ≫ q = b ≫ q)
    (h : ∀ (B : Type) [CommRing B] [IsLocalRing B] [IsArtinianRing B]
      (t : Spec (CommRingCat.of B) ⟶ X), t ≫ a = t ≫ b) : a = b := by
  apply Scheme.Cover.hom_ext X.affineOpenCover.openCover
  intro j
  let u := X.affineOpenCover.f j
  let _ : IsNoetherianRing (X.affineOpenCover.X j) :=
    isLocallyNoetherian_Spec.mp (isLocallyNoetherian_of_isOpenImmersion u)
  apply affineExt q (u ≫ a) (u ≫ b) (by rw [Category.assoc, he, Category.assoc])
  intro B _ _ _ t
  rw [← Category.assoc, ← Category.assoc, h B (t ≫ u)]

variable {S : Scheme.{0}} [IsLocallyNoetherian S] {g n : ℕ}
    {F G : StableMarkedCurveFamily S g n}

/-- Equality of marked arrows over an arbitrary locally Noetherian base is detected
by all local Artinian base changes. -/
theorem actualStableMarked_eq_of_artinTests (a b : F ⟶ G)
    (h : ∀ (B : Type) [CommRing B] [IsLocalRing B] [IsArtinianRing B]
      (y : Spec (CommRingCat.of B) ⟶ S),
      (cartesianStableFamilyFunctor y).map a = (cartesianStableFamilyFunctor y).map b) :
    a = b := by
  let _ : IsProper F.prestable.projection := F.prestable.proper
  let _ : IsLocallyNoetherian F.prestable.curve :=
    LocallyOfFiniteType.isLocallyNoetherian F.prestable.projection
  let _ : IsProper G.prestable.projection := G.prestable.proper
  apply MarkedFamilyIso.ext_iso
  apply Iso.ext
  apply actualNoetherianHom_eq_of_artinPoints G.prestable.projection a.iso.hom b.iso.hom
    (a.hom_over.trans b.hom_over.symm)
  intro B _ _ _ t
  let y := t ≫ F.prestable.projection
  let u := pullback.lift t (𝟙 _) (Category.id_comp y).symm
  have lift (f : F ⟶ G) :
      u ≫ ((cartesianStableFamilyFunctor y).map f).iso.hom ≫
        pullback.fst G.prestable.projection y = t ≫ f.iso.hom := by
    rw [show ((cartesianStableFamilyFunctor y).map f).iso.hom ≫
          pullback.fst G.prestable.projection y =
          pullback.fst F.prestable.projection y ≫ f.iso.hom from
          f.cartesian_hom_fst y F.prestable.section_eq G.prestable.section_eq,
        ← Category.assoc, pullback.lift_fst]
  rw [← lift a, ← lift b, h B y]

end WP.AlgebraicGeometry.MarkedCurves
