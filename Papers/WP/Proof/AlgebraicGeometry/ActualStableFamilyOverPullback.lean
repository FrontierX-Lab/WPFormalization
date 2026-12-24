import Papers.WP.Proof.AlgebraicGeometry.ActualStableFamilyOverCategory

/-! Cartesian lifts and comparison with the original groupoids of stable families. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves.StableMarkedFamilyOver

variable {U T : Scheme.{0}} {g n : ℕ} (G : StableMarkedFamilyOver U g n)

/-- The base change in the total category is the ordinary marked pullback. -/
def pull [IsLocallyNoetherian T] (u : T ⟶ G.base) : StableMarkedFamilyOver U g n where
  base := T
  noetherian := inferInstance
  ground := u ≫ G.ground
  family := cartesianStableFamily G.family u

/-- The chosen lift has the universal property proved in `lift_unique`. -/
def pullMap [IsLocallyNoetherian T] (u : T ⟶ G.base) : G.pull u ⟶ G where
  baseMap := u
  totalMap := pullback.fst G.family.prestable.projection u
  ground_eq := rfl
  square := IsPullback.of_hasPullback _ _
  marks := cartesianMarks_fst G.family.prestable.projection u G.family.prestable.marks
    G.family.prestable.section_eq

variable (F : StableMarkedFamilyOver U g n) (u : F.base ⟶ G.base)

private theorem squareOf (f : F ⟶ G) (e : f.baseMap = u) :
    IsPullback f.totalMap F.family.prestable.projection G.family.prestable.projection u := by
  rw [← e]
  exact f.square

private def toIso (a : { a : F ⟶ G // a.baseMap = u }) :
    F.family ⟶ cartesianStableFamily G.family u := by
  have h : IsPullback a.val.totalMap F.family.prestable.projection
      G.family.prestable.projection u := squareOf G F u a.val a.property
  refine ⟨h.isoPullback, h.isoPullback_hom_snd, ?_⟩
  intro j
  apply pullback.hom_ext
  · rw [Category.assoc, h.isoPullback_hom_fst, a.val.marks, a.property]
    exact (cartesianMarks_fst _ _ _ G.family.prestable.section_eq j).symm
  · rw [Category.assoc, h.isoPullback_hom_snd, F.family.prestable.section_eq]
    exact (cartesianMarks_snd _ _ _ G.family.prestable.section_eq j).symm

private def vertical (hu : u ≫ G.ground = F.ground)
    (e : F.family ⟶ cartesianStableFamily G.family u) : F ⟶ G.pull u where
  baseMap := 𝟙 F.base
  totalMap := e.iso.hom
  ground_eq := (Category.id_comp _).trans hu
  square := IsPullback.of_horiz_isIso ⟨e.hom_over.trans (Category.comp_id _).symm⟩
  marks j := (e.marks j).trans (Category.id_comp _).symm

set_option maxHeartbeats 1600000 in
-- Compare the underlying pullback isomorphisms on both projections of the marked family.
/-- The fibre over a specified map of tests consists exactly of the original
isomorphisms of ordered marked families to the pullback. -/
def arrowEquiv (hu : u ≫ G.ground = F.ground) :
    { a : F ⟶ G // a.baseMap = u } ≃ (F.family ⟶ cartesianStableFamily G.family u) where
  toFun := toIso G F u
  invFun e := ⟨vertical G F u hu e ≫ G.pullMap u, Category.id_comp u⟩
  left_inv a := by
    apply Subtype.ext
    apply Arrow.ext ((Category.id_comp u).trans a.property.symm)
    have h : IsPullback a.val.totalMap F.family.prestable.projection
        G.family.prestable.projection u := squareOf G F u a.val a.property
    exact h.isoPullback_hom_fst
  right_inv e := by
    apply MarkedFamilyIso.ext_iso
    apply Iso.ext
    apply pullback.hom_ext
    · let a := vertical G F u hu e ≫ G.pullMap u
      have ha : a.baseMap = u := Category.id_comp u
      have h : IsPullback a.totalMap F.family.prestable.projection
          G.family.prestable.projection u := squareOf G F u a ha
      exact h.isoPullback_hom_fst
    · let b := vertical G F u hu e ≫ G.pullMap u
      exact (toIso G F u ⟨b, Category.id_comp u⟩).hom_over.trans e.hom_over.symm

theorem arrowEquiv_total (hu : u ≫ G.ground = F.ground)
    (a : { a : F ⟶ G // a.baseMap = u }) :
    (arrowEquiv G F u hu a).iso.hom ≫ pullback.fst G.family.prestable.projection u =
      a.val.totalMap := by
  have h : IsPullback a.val.totalMap F.family.prestable.projection
      G.family.prestable.projection u := squareOf G F u a.val a.property
  exact h.isoPullback_hom_fst

end WP.AlgebraicGeometry.MarkedCurves.StableMarkedFamilyOver
