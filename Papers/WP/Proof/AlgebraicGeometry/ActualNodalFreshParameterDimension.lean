import Papers.WP.Proof.AlgebraicGeometry.ActualRationalTwoComponentScheme
import Papers.WP.Proof.AlgebraicGeometry.ActualNodalComponentSmoothPoint
import Papers.WP.Proof.AlgebraicGeometry.ActualOpenNodalFibre
import Papers.WP.Proof.AlgebraicGeometry.ActualTrinionSmoothRelativeDimension

/-! The universal extra smooth mark has relative dimension one over every stable family. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open WP.Geometry.Prestable TopologicalSpace
open WP.Geometry.ProjectiveLineRigidity WP.Geometry.NonzeroProjectiveLine

namespace WP.AlgebraicGeometry.MarkedCurves.RationalGluing

local notation "ground" => Spec (CommRingCat.of ℂ)

variable {n : ℕ} {A B C : Model n} {T S : Scheme.{0}}

variable {g : ℕ}

private theorem dimension_eq (F : StableMarkedCurveFamily S g n)
    (t : T ⟶ F.prestable.curve) [IsOpenImmersion t] (x : T)
    (d : ℕ) (h : SmoothOfRelativeDimension d (t ≫ F.prestable.projection)) : d = 1 := by
  let K := AlgebraicClosure (T.residueField x)
  let z := Spec.algebraMap (T.residueField x) K ≫ T.fromSpecResidueField x
  let q := F.prestable.projection
  let p := t ≫ q
  let y := z ≫ p
  let j := actualScalarChartMap y q p t rfl
  have : IsOpenImmersion j := MorphismProperty.of_isPullback
    (actualScalarChartMap_isPullback y q p t rfl).flip inferInstance
  have hn := (F.prestable.geometricFibres K y).nodal
  have hw : AtWorstNodal (pullback.fst y p) := by
    rw [← actualScalarChartMap_fst y q p t rfl, ← pullbackSymmetry_hom_comp_snd y q]
    exact atWorstNodal_openImmersion _ j
      (atWorstNodal_openImmersion _ (pullbackSymmetry y q).hom hn)
  let u := pullback.lift (𝟙 _) z (show 𝟙 _ ≫ y = z ≫ p from Category.id_comp y)
  have hz := irreducibleComponent_mem_irreducibleComponents (u (IsLocalRing.closedPoint K))
  obtain ⟨V, v, hv, a, _, hc⟩ :=
    actualNodal_componentGenericPoint_smoothAt (pullback.fst y p) hw hz
      (hz.1.isGenericPoint_genericPoint (isClosed_of_mem_irreducibleComponents _ hz))
  have hb : SmoothOfRelativeDimension d (pullback.fst y p) :=
    MorphismProperty.pullback_fst _ _ h
  exact smoothRelativeDimension_eq_of_nonempty _ a d 1
    (HasRingHomProperty.comp_of_isOpenImmersion (P := @SmoothOfRelativeDimension d) v _ hb) hc

/-- On every smooth open of a stable family the relative dimension is exactly one,
as detected at generic points of the original geometric fibres. -/
theorem smooth_open_dimension (F : StableMarkedCurveFamily S g n)
    (t : T ⟶ F.prestable.curve) [IsOpenImmersion t] [Smooth (t ≫ F.prestable.projection)] :
    SmoothOfRelativeDimension 1 (t ≫ F.prestable.projection) := by
  classical
  choose U d hx hU using actualSmooth_exists_fixedRelativeDimensionNeighbourhood
    (t ≫ F.prestable.projection)
  have hc : ⨆ x, U x = ⊤ := by
    rw [eq_top_iff]
    exact fun x _ => Opens.mem_iSup.mpr ⟨x, hx x⟩
  apply (IsZariskiLocalAtSource.iff_of_iSup_eq_top U (P := @SmoothOfRelativeDimension 1) hc).mpr
  intro x
  have he := dimension_eq F ((U x).ι ≫ t) ⟨x, hx x⟩ (d x)
    (by rw [Category.assoc]; exact hU x)
  exact he ▸ hU x

open NodalFreshMark

/-- The true smooth complement of the marked sections over a stable family. -/
theorem parameter_dimension (F : StableMarkedCurveFamily S g n) :
    SmoothOfRelativeDimension 1 (base F) := by
  have := F.prestable.lfp
  have hs : Smooth (point F ≫ F.prestable.projection) := by
    apply Scheme.Hom.smoothLocus_eq_top_iff.mp
    rw [← Scheme.Hom.preimage_smoothLocus_eq]
    apply top_unique
    intro x _
    exact x.property.1
  exact smooth_open_dimension F (point F)

end WP.AlgebraicGeometry.MarkedCurves.RationalGluing
