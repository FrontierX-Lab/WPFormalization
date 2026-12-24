import Papers.WP.Proof.AlgebraicGeometry.ActualForgetOnlyMarkStableLocusArrow
import Papers.WP.Proof.AlgebraicGeometry.ActualForgetOnlyMarkStableLocusOpen

/-! Represent the stable open on the category of marked families over complex tests. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves.StableMarkedFamilyOver

private abbrev M (g : ℕ) := StableMarkedFamilyOver (Spec (CommRingCat.of ℂ)) g 1

variable {g : ℕ} (h : 2 < 2 * g) (F : M g)

private abbrev D := actualForgetOnlyMarkStableOpen F.ground F.family h
private abbrev stable := HasFiniteGeometricAutomorphisms
  (actualPointedPrestableForgetLast (n := 0) F.family.prestable)

/-- The original marked family over its unchanged open. -/
def unchangedPart : M g := F.pull (D h F).ι

/-- This arrow is the actual open restriction of the original family. -/
def unchangedInclusion : unchangedPart h F ⟶ F := F.pullMap (D h F).ι

/-- Forgetting the mark on the restricted family needs no stabilization. -/
theorem unchangedPart_stable : stable (unchangedPart h F) :=
  (actualForgetOnlyMarkStableOpenFamily F.ground F.family h).stable

variable {F G H : M g}

private theorem cancelInclusion {u v : F ⟶ unchangedPart h G}
    (e : u ≫ unchangedInclusion h G = v ≫ unchangedInclusion h G) : u = v := by
  have hu : u.baseMap = v.baseMap := by
    apply (cancel_mono (D h G).ι).mp
    exact congrArg Arrow.baseMap e
  apply Arrow.ext hu
  apply (unchangedInclusion h G).square.hom_ext
  · exact congrArg Arrow.totalMap e
  · exact u.square.w.trans ((congrArg (_ ≫ ·) hu).trans v.square.w.symm)

/-- The universal property concerns arrows of families, including their total maps
and markings, with no flatness condition on the map of bases. -/
theorem unchangedInclusion_factor_iff (a : F ⟶ G) :
    (∃! b : F ⟶ unchangedPart h G, b ≫ unchangedInclusion h G = a) ↔ stable F := by
  constructor
  · rintro ⟨b, eb, _⟩
    apply (unchanged_iff_range a).mpr
    rw [← eb]
    rintro _ ⟨t, rfl⟩
    exact (show ↥(D h G) from b.baseMap t).property
  · intro hs
    have hr : Set.range a.baseMap ⊆ Set.range (D h G).ι := by
      rw [Scheme.Opens.range_ι]
      exact (unchanged_iff_range a).mp hs
    let v := IsOpenImmersion.lift (D h G).ι a.baseMap hr
    obtain ⟨b, ⟨_, hb⟩, _⟩ := lift_unique a (unchangedInclusion h G) v
      (IsOpenImmersion.lift_fac _ _ hr)
    exact ⟨b, hb, fun _ he => cancelInclusion h (he.trans hb.symm)⟩

private theorem existsMap (a : F ⟶ G) :
    ∃ b : unchangedPart h F ⟶ unchangedPart h G,
      b ≫ unchangedInclusion h G = unchangedInclusion h F ≫ a :=
  ((unchangedInclusion_factor_iff h (unchangedInclusion h F ≫ a)).mpr
    (unchangedPart_stable h F)).exists

private def res (a : F ⟶ G) := (existsMap h a).choose

private theorem res_fac (a : F ⟶ G) :
    res h a ≫ unchangedInclusion h G = unchangedInclusion h F ≫ a :=
  (existsMap h a).choose_spec

/-- Restriction to the maximal open on which forgetting is already stable. -/
def unchangedFunctor : M g ⥤ M g where
  obj := unchangedPart h
  map a := res h a
  map_id X := by
    apply cancelInclusion h
    rw [res_fac, Category.id_comp, Category.comp_id]
  map_comp a b := by
    apply cancelInclusion h
    rw [res_fac, Category.assoc, res_fac, ← Category.assoc (res h a), res_fac, Category.assoc]

/-- The inclusions commute with every arrow in the total category. -/
def unchangedCounit : unchangedFunctor h ⟶ 𝟭 (M g) where
  app X := unchangedInclusion h X
  naturality _ _ a := res_fac h a

/-- The inclusion is Cartesian on the underlying test schemes. -/
theorem unchangedFunctor_cartesian (a : F ⟶ G) :
    IsPullback ((unchangedFunctor h).map a).baseMap (D h F).ι (D h G).ι a.baseMap := by
  apply IsOpenImmersion.isPullback
  · exact congrArg Arrow.baseMap (res_fac h a).symm
  · simp only [Scheme.Opens.opensRange_ι]
    exact SetLike.coe_injective (unchangedLocus_arrow a).symm

end WP.AlgebraicGeometry.MarkedCurves.StableMarkedFamilyOver
