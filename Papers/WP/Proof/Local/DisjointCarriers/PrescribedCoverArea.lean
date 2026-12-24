import Papers.WP.Proof.Geometry.NativeQuotientGeometry.Area
import Papers.WP.Proof.Local.CosetUnfolding.PhysicalCovolume
import Papers.WP.Proof.Local.AreaRootedClasses.ReRooting
import Papers.WP.Proof.Spectral.Funnel.QuotientConjugacy.ConjugateCoreArea

/-! A finite family of placed original convex cores covers the actual
parent quotient with area bounded by the sum of their physical areas. -/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 900000

open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups Pointwise ENNReal

namespace WP.V5.Stage1.DisjointCarriers

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.BorderedWP
open WP.V5.Spectral.QuotientConjugacyProof WP.V5.Stage1.NativeQuotient

private def coreDirichletPiece (G : SurfaceGroup) : Set ℍ :=
  CoreCover.coreDomain (Deck G) ∩ dirichletDomain G

private theorem measurableSet_coreDirichletPiece (G : SurfaceGroup) :
    MeasurableSet (coreDirichletPiece G) :=
  (CoreCover.coreDomain_closed (Deck G)).measurableSet.inter (measurable_dirichletDomain G)

private theorem volume_coreDirichletPiece (G : SurfaceGroup) :
    volume (coreDirichletPiece G) = convexCoreArea G := by
  unfold convexCoreArea area
  rw [Measure.map_apply (measurable_projection G) (measurableSet_convexCoreRegion G),
    Measure.restrict_apply ((measurable_projection G) (measurableSet_convexCoreRegion G)),
    preimage_convexCoreRegion]
  rfl

private theorem volume_placedCoreDirichletPiece (G : SurfaceGroup) (q : PSL2) :
    volume (q • coreDirichletPiece G) = convexCoreArea G := by
  have hPre : (fun z : ℍ => q⁻¹ • z) ⁻¹' coreDirichletPiece G = q • coreDirichletPiece G := by
    ext z
    constructor
    · intro hz
      exact ⟨q⁻¹ • z,hz,smul_inv_smul q z⟩
    · rintro ⟨y,hy,rfl⟩
      simpa only [mem_preimage, inv_smul_smul] using hy
  rw [← hPre, (WP.V5.RootedHolonomy.measurePreserving_psl q⁻¹).measure_preimage
    (measurableSet_coreDirichletPiece G).nullMeasurableSet, volume_coreDirichletPiece]

/-- The placed child cores cover the literal Poincaré plane up to parent
deck translates. Their own Dirichlet pieces still cover it after the
child action is included in the parent. The original parent area is
bounded by the sum of the original convex-core areas. -/
theorem original_area_univ_le_sum_convex_core_areas
    (Γ : SurfaceGroup) {ι : Type*} [Fintype ι]
    (child : ι → SurfaceGroup) (q : ι → PSL2)
    (hInc : ∀ i, (Deck (child i)).map (MulAut.conj (q i)).toMonoidHom ≤ Deck Γ)
    (hCover : ∀ z : ℍ, ∃ (i : ι) (a : Deck Γ) (x : ℍ),
      x ∈ CoreCover.coreDomain (Deck (child i)) ∧ (a : PSL2) • (q i • x) = z) :
    area Γ univ ≤ ∑ i, convexCoreArea (child i) := by
  let _ : DiscreteTopology (Deck Γ) := Γ.property.1
  let _ : SMulInvariantMeasure (Deck Γ) ℍ volume :=
    ⟨fun a _ h => (WP.V5.RootedHolonomy.measurePreserving_psl (a : PSL2)).measure_preimage
      h.nullMeasurableSet⟩
  let W (i : ι) : Set ℍ := q i • coreDirichletPiece (child i)
  have hWhole : (⋃ i, ⋃ a : Deck Γ, a • W i) = univ := by
    apply eq_univ_of_forall
    intro z
    obtain ⟨i,a,x,hx,ha⟩ := hCover z
    obtain ⟨w, hDirichlet, hw⟩ := exists_mem_nativeDirichletDomain (child i) x
    have hxProj : projection (child i) x ∈ convexCoreRegion (child i) := ⟨x,hx,rfl⟩
    have hwProj : projection (child i) w ∈ convexCoreRegion (child i) := hw.symm ▸ hxProj
    have hwCore : w ∈ CoreCover.coreDomain (Deck (child i)) := by
      rw [← preimage_convexCoreRegion]
      exact hwProj
    obtain ⟨c,hcw⟩ := (projection_eq_iff (child i) w x).mp hw
    let b : Deck Γ := ⟨(MulAut.conj (q i)) (c : PSL2), hInc i ⟨c,c.property,rfl⟩⟩
    have hq : q i • w ∈ W i := ⟨w,⟨hwCore,hDirichlet⟩,rfl⟩
    have hRel : (b : PSL2) • (q i • w) = q i • x := by
      change ((MulAut.conj (q i)) (c : PSL2)) • (q i • w) = _
      rw [MulAut.conj_apply, ← mul_smul, mul_assoc, inv_mul_cancel, mul_one, mul_smul]
      exact congrArg (fun y : ℍ => q i • y) hcw
    refine mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨a*b, q i • w, hq, ?_⟩⟩
    change ((a : PSL2) * (b : PSL2)) • (q i • w) = z
    rw [mul_smul, hRel, ha]
  have hOne (i : ι) :
      volume (⋃ a : Deck Γ, a • W i ∩ dirichletDomain Γ) ≤ convexCoreArea (child i) := by
    calc
      _ ≤ ∑' a : Deck Γ, volume (a • W i ∩ dirichletDomain Γ) := measure_iUnion_le _
      _ = volume (W i) := ((native_dirichletDomain_isFundamental Γ).measure_eq_tsum (W i)).symm
      _ = convexCoreArea (child i) := volume_placedCoreDirichletPiece (child i) (q i)
  calc
    area Γ univ = volume (dirichletDomain Γ) := area_univ Γ
    _ = volume (⋃ i, ⋃ a : Deck Γ, a • W i ∩ dirichletDomain Γ) := by
      simp only [← Set.iUnion_inter, hWhole, univ_inter]
    _ ≤ ∑ i, volume (⋃ a : Deck Γ, a • W i ∩ dirichletDomain Γ) :=
      measure_iUnion_fintype_le _ _
    _ ≤ ∑ i, convexCoreArea (child i) := Finset.sum_le_sum fun i _ => hOne i

/-- The original parent, already realized as a discrete torsion-free PSL
surface group, has finite positive area when the placed finite-area
child cores cover its actual quotient. -/
theorem original_cofinite_of_convex_core_cover
    (Γ : SurfaceGroup) {ι : Type*} [Fintype ι]
    (child : ι → SurfaceGroup) (q : ι → PSL2)
    (hInc : ∀ i, (Deck (child i)).map (MulAut.conj (q i)).toMonoidHom ≤ Deck Γ)
    (hCover : ∀ z : ℍ, ∃ (i : ι) (a : Deck Γ) (x : ℍ),
      x ∈ CoreCover.coreDomain (Deck (child i)) ∧ (a : PSL2) • (q i • x) = z)
    (hFinite : ∀ i, convexCoreArea (child i) ≠ ⊤) : IsCofinite Γ :=
  ⟨CosetUnfolding.actual_area_ne_zero Γ,
    ne_top_of_le_ne_top (ENNReal.sum_ne_top.mpr fun i _ => hFinite i)
      (original_area_univ_le_sum_convex_core_areas Γ child q hInc hCover)⟩

/-- The conjugated child decks already generate enough true axes to
fill the parent core when their placed cores cover the quotient. -/
theorem original_coreDomain_eq_univ_of_convex_core_cover
    (Γ : SurfaceGroup) {ι : Type*} (child : ι → SurfaceGroup) (q : ι → PSL2)
    (hInc : ∀ i, (Deck (child i)).map (MulAut.conj (q i)).toMonoidHom ≤ Deck Γ)
    (hCover : ∀ z : ℍ, ∃ (i : ι) (a : Deck Γ) (x : ℍ),
      x ∈ CoreCover.coreDomain (Deck (child i)) ∧ (a : PSL2) • (q i • x) = z) :
    CoreCover.coreDomain (Deck Γ) = univ := by
  apply eq_univ_of_forall
  intro z
  obtain ⟨i,a,x,hx,rfl⟩ := hCover z
  let Δ := TupleIntegral.reframedSurface (child i) (q i)⁻¹
  have hReframe : (Deck (child i)).map (MulAut.conj (q i)).toMonoidHom = Deck Δ := by
    simpa only [Δ, inv_inv] using AreaRootedClasses.reframed_group_map (child i) (q i)⁻¹
  have hDeck : Deck Δ ≤ Deck Γ := hReframe ▸ hInc i
  apply coreDomain_deck_invariant Γ a
  apply CoreCover.coreDomain_mono hDeck
  rw [conjugate_coreDomain (child i) Δ (q i) hReframe]
  exact ⟨x,hx,rfl⟩

end WP.V5.Stage1.DisjointCarriers
