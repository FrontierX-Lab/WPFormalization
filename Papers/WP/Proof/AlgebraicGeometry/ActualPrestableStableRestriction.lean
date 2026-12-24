import Papers.WP.Proof.AlgebraicGeometry.ActualPrestableStabilityOpen
import Papers.WP.Proof.AlgebraicGeometry.ActualStableArtinAtlasCriterion

/-! Restricting a prestable family to its full stability locus preserves
any given Cartesian presentation of a stable marked curve. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open WP.Geometry.Prestable WP.AlgebraicGeometry.AffineH1 WP.AlgebraicGeometry.ProjectiveH1

namespace WP.AlgebraicGeometry.MarkedCurves.PrestableLog


local notation "U" => Spec (CommRingCat.of ℂ)

variable {S T : Scheme.{0}} {g n : ℕ} [IsLocallyNoetherian S]
    (F : PointedPrestableFamily S g n) (q : S ⟶ U) (hr : 2 < 2 * g + n)

def locus (F : PointedPrestableFamily S g n) (q : S ⟶ U) (hr : 2 < 2 * g + n) : S.Opens :=
  ⟨actualPointedPrestableGeometricStabilitySet F, stability_open F q hr⟩

local notation "W" => locus F q hr

def stablePart :
    StableMarkedFamilyOver U g n where
  base := (W).toScheme
  noetherian := isLocallyNoetherian_of_isOpenImmersion (W).ι
  ground := (W).ι ≫ q
  family := actualPointedPrestable_stableFamilyOnOpen F (W) (Set.Subset.refl _)

local notation "B" => stablePart F q hr

theorem lift_stable (G : StableMarkedCurveFamily T g n) (b : T ⟶ S)
    (v : G.prestable.curve ⟶ F.curve) (hv : IsPullback v G.prestable.projection F.projection b)
    (hm : ∀ j, G.prestable.marks j ≫ v = b ≫ F.marks j) :
    ∃ (t : T ⟶ (B).base) (a : G.prestable.curve ⟶ (B).family.prestable.curve),
      t ≫ (W).ι = b ∧ IsPullback a G.prestable.projection (B).family.prestable.projection t ∧
      ∀ i, G.prestable.marks i ≫ a = t ≫ (B).family.prestable.marks i := by
  let p := F.projection
  let r := G.prestable.projection
  have hs : Set.range b ⊆ Set.range (W).ι := by
    rw [Scheme.Opens.range_ι]
    change Set.range b ⊆ actualPointedPrestableGeometricStabilitySet F
    intro s hs K _ _ y hy
    exact actualStableScalarModel_finiteMarkedAutomorphisms_at_image G b p
      hv.flip.isoPullback hv.flip.isoPullback_hom_fst F.marks F.section_eq
      (fun i => by rw [hv.flip.isoPullback_hom_snd, hm]) y (hy.symm ▸ hs)
  let t := IsOpenImmersion.lift (W).ι b hs
  have ht : t ≫ (W).ι = b := IsOpenImmersion.lift_fac _ _ _
  let a := pullback.lift v (r ≫ t) (show v ≫ p = (r ≫ t) ≫ (W).ι by
    rw [Category.assoc, ht]; exact hv.w)
  have ha : a ≫ pullback.fst p (W).ι = v := pullback.lift_fst _ _ _
  have hb : a ≫ pullback.snd p (W).ι = r ≫ t := pullback.lift_snd _ _ _
  refine ⟨t, a, ht, ?_, fun i => ?_⟩
  · apply IsPullback.of_right _ hb (IsPullback.of_hasPullback p (W).ι)
    rw [ha, ht]
    exact hv
  · change G.prestable.marks i ≫ a =
      t ≫ cartesianMarks p (W).ι F.marks F.section_eq i
    apply pullback.hom_ext
    · rw [Category.assoc, ha, hm, Category.assoc, cartesianMarks_fst, ← Category.assoc, ht]
    · rw [Category.assoc, hb, Category.assoc, cartesianMarks_snd, ← Category.assoc,
        show G.prestable.marks i ≫ r = 𝟙 _ from G.prestable.section_eq i, Category.id_comp,
        Category.comp_id]

end WP.AlgebraicGeometry.MarkedCurves.PrestableLog
