import Papers.WP.Proof.AlgebraicGeometry.ActualValuationEtaleSection
import Papers.WP.Proof.AlgebraicGeometry.ActualStableAtlasFiniteTypeTest
import Papers.WP.Proof.AlgebraicGeometry.ActualMarkedSpanCotangentComparison
import Papers.WP.Proof.AlgebraicGeometry.ActualMarkedChartArbitraryBaseChange

/-! Lifting the entire marked valuation family to one chart of an étale atlas. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits IsLocalRing

namespace WP.AlgebraicGeometry.MarkedCurves.StableMarkedFamilyOver

open WP.Geometry.Prestable

private abbrev U := Spec (CommRingCat.of ℂ)

variable {V : Type} [CommRing V] [IsDomain V] [ValuationRing V]
    (K : Type) [Field K] [Algebra V K] [IsFractionRing V K] [IsAlgClosed K]
    {g n : ℕ} {ι : Type} {Y : ι → StableMarkedFamilyOver U g n}
    {q : Spec (CommRingCat.of V) ⟶ U}
    {G : StableMarkedCurveFamily (Spec (CommRingCat.of V)) g n}

include K

/-- A single chart represents the given family over the entire valuation ring. -/
theorem AtlasAt.valuation_model (h : AtlasAt Y q G) :
    ∃ (i : ι) (s : Spec (CommRingCat.of V) ⟶ (Y i).base),
      s ≫ (Y i).ground = q ∧ Nonempty (G ⟶ cartesianStableFamily (Y i).family s) := by
  obtain ⟨P,C,_,he,hc⟩ := h
  obtain ⟨i,z,hz⟩ := hc (closedPoint V)
  let _ := he i
  obtain ⟨w,hw,_⟩ := HenselianValuation.section_at K (C i).left z hz
  let s := w ≫ (C i).right
  have hs : s ≫ (Y i).ground = q := by
    dsimp only [s]
    rw [Category.assoc, ← (C i).comm, ← Category.assoc, hw, Category.id_comp]
  have a : cartesianStableFamily G (w ≫ (C i).left) ⟶
      cartesianStableFamily (Y i).family s := ((C i).reindex w).onCartesianFamilies
  rw [hw] at a
  exact ⟨i,s,hs,⟨(cartesianStableFamilyIdentity.app G).inv ≫ a⟩⟩

/-- Testing the atlas on locally Noetherian bases suffices, even for a valuation
ring of arbitrary rank with algebraically closed fraction field. -/
theorem valuation_model_of_chartAtlas [∀ i, LocallyOfFinitePresentation (Y i).ground]
    (hr : 2 < 2 * g + n) (h : chartAtlas Y) (q : Spec (CommRingCat.of V) ⟶ U)
    (G : StableMarkedCurveFamily (Spec (CommRingCat.of V)) g n) :
    ∃ (i : ι) (s : Spec (CommRingCat.of V) ⟶ (Y i).base),
      s ≫ (Y i).ground = q ∧ Nonempty (G ⟶ cartesianStableFamily (Y i).family s) :=
  AtlasAt.valuation_model K
    (atlasAt_spec_of_finiteType Y hr ((chartAtlas_iff_finiteType Y hr).mp h) V q G)

end WP.AlgebraicGeometry.MarkedCurves.StableMarkedFamilyOver
