import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneBridgeOriginal

/-! The retained morphism has exactly the two branches of the old node. -/


noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open WP.Geometry WP.Geometry.Prestable WP.Geometry.ComponentStability

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget.Fibre

open Clutch.Contract WP.Geometry.SectionConormal WP.Geometry.SectionConormal.Comparison
open WP.AlgebraicGeometry.CurveGenus WP.AlgebraicGeometry.AffineH1 Opposite
open SepTree.Cutting

local notation "k" => Spec (CommRingCat.of ℂ)
local notation "o" => IsLocalRing.closedPoint ℂ

namespace Bridge

variable {Y X Z E : Scheme.{0}} {q : Y ⟶ k} {s : k ⟶ Y} {r : X ⟶ Y} {c : Z ⟶ Y}

variable [ny : IsNoetherian Y] [ry : IsReduced Y] [ft : LocallyOfFiniteType q]
    [nx : IsNoetherian X] [rx : IsReduced X] [cs : IsClosedImmersion s]

local notation "ν" => Scheme.Hom.fromNormalization (actualGenericStalkCoproductMap Y)
local notation "N" => Scheme.Hom.normalization (actualGenericStalkCoproductMap Y)
local notation "Ω" => actualNodalSmoothComplement (r ≫ q)

abbrev Branches (r : X ⟶ Y) (s : k ⟶ Y) := {a : k ⟶ X // a ≫ r = s}

omit cs in
theorem two_full (hn : AtWorstNodal q) (hs : s ≫ q = 𝟙 _) (he : ¬ SmoothAt q (s o)) :
    Nonempty (Bool ≃ Branches ν s) := by
  let d := actualNodalSingularι q
  obtain ⟨t, ht⟩ := closed_lift (r := d) s (by
    unfold d
    rw [actualNodalSingularι_range]
    rintro _ ⟨w, rfl⟩
    rw [Subsingleton.elim w o]
    exact he)
  obtain ⟨e⟩ := actualNormalizedConductor_rationalNodeFibre_two q s hs
    ((hn _).resolve_left he).some
  let l := pullback.fst ν d
  let m := pullback.snd ν d
  have hh : l ≫ ν = m ≫ d := pullback.condition
  let a : Branches (l ≫ ν) s ≃ Branches m t := Equiv.subtypeEquivRight (fun w => by
    rw [hh, ← Category.assoc, ← ht, cancel_mono])
  let b : Branches m t ≃ Branches ν s := (actualCartesianRationalPointFibreEquiv
    (IsPullback.of_hasPullback ν d) t).trans (Equiv.subtypeEquivRight fun _ => by rw [ht])
  exact ⟨e.trans (a.trans b)⟩

omit ny nx rx ry ft cs in
theorem Retained.inside_smooth (H : Retained q s r) {a : k ⟶ X} (ha : a ≫ r = s) :
    Set.range a ⊆ Set.range (Ω).ι := by
  rw [Scheme.Opens.range_ι]
  rintro _ ⟨x, rfl⟩
  change a x ∉ Set.range (actualNodalSingularι (r ≫ q))
  rw [actualNodalSingularι_range]
  exact fun h => h (H.regular _ ⟨x, congrArg (fun f : k ⟶ Y => f x) ha.symm⟩)

omit nx rx ft cs in
theorem Retained.full_equiv [IsReduced N] [IsFinite ν]
    (H : Retained q s r) (hy : AtWorstNodal q)
    {u : N ⟶ X} (hu : u ≫ r = ν)
    {v : (Ω).toScheme ⟶ N} (hv : v ≫ ν = (Ω).ι ≫ r) (hvu : v ≫ u = (Ω).ι) :
    Nonempty (Branches ν s ≃ Branches r s) := by
  let f : Branches ν s → Branches r s := fun a =>
    ⟨a.val ≫ u, by rw [Category.assoc, hu, a.property]⟩
  have hsur : Function.Surjective f := by
    rintro ⟨b, hb⟩
    let t := IsOpenImmersion.lift (Ω).ι b (H.inside_smooth hb)
    have ht : t ≫ (Ω).ι = b := IsOpenImmersion.lift_fac _ _ _
    have ha : (t ≫ v) ≫ ν = s := by rw [Category.assoc, hv, ← Category.assoc, ht, hb]
    refine ⟨⟨t ≫ v, ha⟩, Subtype.ext ?_⟩
    change (t ≫ v) ≫ u = b
    rw [Category.assoc, hvu, ht]
  let V := u ⁻¹ᵁ (Ω)
  let w := u ∣_ (Ω)
  have hwu : w ≫ (Ω).ι = V.ι ≫ u := morphismRestrict_ι _ _
  have hwv : w ≫ v = V.ι := normal_unique hy _ _ (by
    rw [Category.assoc, hv, ← Category.assoc, hwu, Category.assoc, hu])
  have hi (a : Branches ν s) : Set.range a.val ⊆ Set.range V.ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨x, rfl⟩
    have he := H.inside_smooth (f a).property (Set.mem_range_self x)
    rw [Scheme.Opens.range_ι] at he
    exact he
  let t (a : Branches ν s) := IsOpenImmersion.lift V.ι a.val (hi a)
  have ht (a : Branches ν s) : t a ≫ V.ι = a.val := IsOpenImmersion.lift_fac _ _ _
  have hf (a : Branches ν s) : (t a ≫ w) ≫ (Ω).ι = (f a).val := by
    rw [Category.assoc, hwu, ← Category.assoc, ht]
  have hinj : Function.Injective f := by
    intro a b he
    have h : t a ≫ w = t b ≫ w := (cancel_mono (Ω).ι).mp (by rw [hf, hf, he])
    apply Subtype.ext
    rw [← ht a, ← ht b, ← hwv, ← Category.assoc, ← Category.assoc (t b), h]
  exact ⟨Equiv.ofBijective f ⟨hinj, hsur⟩⟩

theorem Retained.two (H : Retained q s r) (hy : AtWorstNodal q)
    (hx : AtWorstNodal (r ≫ q)) (hs : s ≫ q = 𝟙 _) (he : ¬ SmoothAt q (s o)) :
    Nonempty (Bool ≃ Branches r s) := by
  classical
  have : Nonempty (IrreducibleComponent Y) :=
    ⟨⟨irreducibleComponent (s o), irreducibleComponent_mem_irreducibleComponents _⟩⟩
  have : Finite (IrreducibleComponent Y) := NoetherianSpace.finite_irreducibleComponents.to_subtype
  let _ := Fintype.ofFinite (IrreducibleComponent Y)
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero
    (Fintype.card_pos (α := IrreducibleComponent Y)).ne'
  let e := (finCongr hm.symm).trans (Fintype.equivFin (IrreducibleComponent Y)).symm
  have : IsFinite ν := actualGenericStalkNormalization_isFinite q e
  have : SmoothOfRelativeDimension 1 (ν ≫ q) :=
    actualGenericStalkNormalization_smoothOfRelativeDimension q hy e
  have : Smooth (ν ≫ q) := SmoothOfRelativeDimension.smooth 1 _
  have : IsReduced N := actualSmooth_isReduced (ν ≫ q)
  obtain ⟨u, hu⟩ := H.from_full hy
  obtain ⟨v, hv⟩ := H.to_full hx
  obtain ⟨a⟩ := two_full hy hs he
  obtain ⟨b⟩ := H.full_equiv hy hu hv (H.comp hu hv)
  exact ⟨a.trans b⟩

end Bridge

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget.Fibre
