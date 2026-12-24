import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.IsometricWaistTransport
import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.GlobalHyperbolicIsometry
import Papers.WP.Proof.Local.ConformalWitness.ShortNetwork.NativeMetric
import Papers.WP.Proof.Geometry.NativeQuotientGeometry.Area

/-! Full deck conjugacy preserves the original quotient metric and area,
so it preserves the physical area of the same complementary side. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false

open Set Metric Topology MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal

namespace WP.V5.Local.ConformalWitness.ScreenedFiniteCap

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.BasedCarrier
open WP.V5.Local.ConformalWitness.ShortNetwork WP.V5.Local.WordGraphBorel
open WP.External.HyperbolicPacking WP.V5.Stage1.NativeQuotient

variable {Γ Δ : SurfaceGroup} {E : DeckIsometry} (h : IsometricDeckConjugacy Γ Δ E)

include h in
/-- The actual map of quotient points sends a concrete lift z to E z. -/
def isometricQuotientMap : OrbitSurface Γ → OrbitSurface Δ :=
  Quotient.lift (fun z => projection Δ (E z)) (by
    intro x y hxy
    obtain ⟨a, ha⟩ := (projection_eq_iff Γ x y).mp (Quotient.sound hxy)
    apply (projection_eq_iff Δ _ _).mpr
    refine ⟨isometricDeckEquiv Γ Δ E h a, ?_⟩
    change (isometricDeckEquiv Γ Δ E h a : PSL2) • E x = E y
    rw [← isometricDeckEquiv_action Γ Δ E h a]
    exact congrArg E ha)

@[simp] theorem isometricQuotientMap_projection (x : ℍ) :
    isometricQuotientMap h (projection Γ x) = projection Δ (E x) := rfl

theorem isometricQuotientMap_bijective : Function.Bijective (isometricQuotientMap h) := by
  constructor
  · intro p q hpq
    obtain ⟨x, rfl⟩ := projection_surjective Γ p
    obtain ⟨y, rfl⟩ := projection_surjective Γ q
    obtain ⟨b, hb⟩ := (projection_eq_iff Δ _ _).mp hpq
    let e := isometricDeckEquiv Γ Δ E h
    let a := e.symm b
    refine (projection_eq_iff Γ x y).mpr ⟨a, E.injective ?_⟩
    have he := isometricDeckEquiv_action Γ Δ E h a x
    change E ((a : PSL2) • x) = (e a : PSL2) • E x at he
    rw [show e a = b from e.apply_symm_apply b] at he
    exact he.trans hb
  · intro p
    obtain ⟨x, rfl⟩ := projection_surjective Δ p
    exact ⟨projection Γ (E.symm x), by rw [isometricQuotientMap_projection, E.apply_symm_apply]⟩

/-- The exact original quotient metric, for the complete quotients with
their actual physical distance. -/
theorem quotientDistance_isometricQuotientMap (p q : OrbitSurface Γ) :
    quotientDistance Δ (isometricQuotientMap h p) (isometricQuotientMap h q) =
      quotientDistance Γ p q := by
  obtain ⟨x, rfl⟩ := projection_surjective Γ p
  obtain ⟨y, rfl⟩ := projection_surjective Γ q
  change orbitDistance Δ (E x) (E y) = orbitDistance Γ x y
  let e := isometricDeckEquiv Γ Δ E h
  apply le_antisymm
  · obtain ⟨a, ha⟩ := orbit_minimum Γ x y
    change orbitDistance Γ x y = dist x ((a : PSL2) • y) at ha
    rw [ha, ← E.dist_eq x ((a : PSL2) • y), isometricDeckEquiv_action Γ Δ E h a y]
    exact orbit_le_translate Δ (E x) (E y) (e a)
  · obtain ⟨b, hb⟩ := orbit_minimum Δ (E x) (E y)
    change orbitDistance Δ (E x) (E y) = dist (E x) ((b : PSL2) • E y) at hb
    let a := e.symm b
    have he := isometricDeckEquiv_action Γ Δ E h a y
    change E ((a : PSL2) • y) = (e a : PSL2) • E y at he
    rw [show e a = b from e.apply_symm_apply b] at he
    rw [hb, ← he, E.dist_eq]
    exact orbit_le_translate Γ x y a

include h in
/-- The exact same actual quotient map as an original homeomorphism. -/
def isometricQuotientHomeomorph : OrbitSurface Γ ≃ₜ OrbitSurface Δ := by
  let : MetricSpace (OrbitSurface Γ) := nativeMetric Γ
  let : MetricSpace (OrbitSurface Δ) := nativeMetric Δ
  let e : OrbitSurface Γ ≃ᵢ OrbitSurface Δ := ⟨Equiv.ofBijective _
    (isometricQuotientMap_bijective h), Isometry.of_dist_eq (quotientDistance_isometricQuotientMap h)⟩
  exact e.toHomeomorph

@[simp] theorem isometricQuotientHomeomorph_projection (x : ℍ) :
    isometricQuotientHomeomorph h (projection Γ x) = projection Δ (E x) := rfl

/-- Full conjugacy preserves the literal Dirichlet quotient measure. -/
theorem measurePreserving_isometricQuotientHomeomorph
    (lΓ : SL2Lift (Deck Γ)) (lΔ : SL2Lift (Deck Δ)) :
    MeasurePreserving (isometricQuotientHomeomorph h) (area Γ) (area Δ) := by
  let F := isometricQuotientHomeomorph h
  have hFM : Measurable F := F.continuous.measurable
  refine ⟨hFM, Measure.ext fun s hs => ?_⟩
  rw [Measure.map_apply hFM hs]
  let A := dirichletDomain Γ ∩ projection Γ ⁻¹' (F ⁻¹' s)
  have hA : MeasurableSet A :=
    (measurable_dirichletDomain Γ).inter (hs.preimage (hFM.comp (measurable_projection Γ)))
  have hImg : projection Γ '' A = F ⁻¹' s := by
    ext q
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact hu.2
    · intro hq
      have hh : q ∈ projection Γ '' dirichletDomain Γ := by
        rw [dirichletDomain_image Γ lΓ]
        exact mem_univ q
      obtain ⟨u, hu, rfl⟩ := hh
      exact ⟨u, ⟨hu, hq⟩, rfl⟩
  have hAinj : InjOn (projection Γ) A := (dirichletDomain_injOn Γ).mono inter_subset_left
  have hImgΔ : projection Δ '' (E '' A) = s := by
    rw [image_image]
    calc
      _ = F '' (projection Γ '' A) := by rw [image_image]; rfl
      _ = F '' (F ⁻¹' s) := by rw [hImg]
      _ = s := image_preimage_eq s F.surjective
  have hB : MeasurableSet (E '' A) := E.toHomeomorph.measurableEmbedding.measurableSet_image.mpr hA
  have hBinj : InjOn (projection Δ) (E '' A) := by
    rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩ he
    apply congrArg E
    apply hAinj hu hv
    exact F.injective he
  rw [← hImg, ← hImgΔ, area_image Γ lΓ hA hAinj, area_image Δ lΔ hB hBinj]
  have hm := (hyperbolic_isometry_measurePreserving E E.isometry).measure_preimage hB.nullMeasurableSet
  rwa [Set.preimage_image_eq A E.injective] at hm

private theorem axis_trace_isometricQuotientHomeomorph (a : Deck Γ) (ha : IsAxial (a : PSL2)) :
    isometricQuotientHomeomorph h '' (projection Γ '' axisSet (a : PSL2)) =
      projection Δ '' axisSet (isometricDeckEquiv Γ Δ E h a : PSL2) := by
  rw [axisSet_isometricDeckEquiv h a ha, image_image, image_image]
  rfl

theorem waistOpenSide_isometricWaistSideRoot (p : WaistSideRoot) (Δ : SurfaceGroup) (E : DeckIsometry)
    (h : IsometricDeckConjugacy p.val.1.1 Δ E) :
    let q := isometricWaistSideRoot p Δ E h
    isometricQuotientHomeomorph h '' waistOpenSide p.val.1.1 p.val.1.2 p.val.2 =
      waistOpenSide q.val.1.1 q.val.1.2 q.val.2 := by
  let Γ := p.val.1.1
  let a : Deck Γ := ⟨p.val.1.2, p.property.1⟩
  let F := isometricQuotientHomeomorph h
  have hRoot : projection Γ p.val.2 ∉ projection Γ '' axisSet (a : PSL2) := by
    rintro ⟨z, hz, hp⟩
    obtain ⟨g, hg⟩ := (projection_eq_iff Γ z p.val.2).mp hp
    exact p.property.2.2 (mem_iUnion.mpr ⟨g, z, hz, hg⟩)
  change F '' connectedComponentIn (projection Γ '' axisSet (a : PSL2))ᶜ
    (projection Γ p.val.2) = connectedComponentIn
      (projection Δ '' axisSet (isometricDeckEquiv Γ Δ E h a : PSL2))ᶜ (projection Δ (E p.val.2))
  rw [F.image_connectedComponentIn hRoot, F.image_compl]
  change connectedComponentIn
    (isometricQuotientHomeomorph h '' (projection Γ '' axisSet (a : PSL2)))ᶜ
    (isometricQuotientHomeomorph h (projection Γ p.val.2)) = _
  rw [axis_trace_isometricQuotientHomeomorph h a p.property.2.1, isometricQuotientHomeomorph_projection]

/-- The physical area is identical for the two actual corresponding
open sides, including the value infinity. -/
theorem waistOpenSideArea_isometricWaistSideRoot (p : WaistSideRoot) (Δ : SurfaceGroup)
    (E : DeckIsometry) (h : IsometricDeckConjugacy p.val.1.1 Δ E)
    (lΓ : SL2Lift (Deck p.val.1.1)) (lΔ : SL2Lift (Deck Δ)) :
    let q := isometricWaistSideRoot p Δ E h
    waistOpenSideArea q.val.1.1 q.val.1.2 q.val.2 =
      waistOpenSideArea p.val.1.1 p.val.1.2 p.val.2 := by
  let q := isometricWaistSideRoot p Δ E h
  change waistOpenSideArea Δ q.val.1.2 q.val.2 = _
  rw [waistOpenSideArea_eq_area p.val.1.1 lΓ _ p.property.1 p.property.2.1,
    waistOpenSideArea_eq_area Δ lΔ _ q.property.1 q.property.2.1]
  let S := waistOpenSide p.val.1.1 p.val.1.2 p.val.2
  let F := isometricQuotientHomeomorph h
  have he : F '' S = waistOpenSide Δ q.val.1.2 q.val.2 :=
    waistOpenSide_isometricWaistSideRoot p Δ E h
  rw [← he]
  have hS : MeasurableSet S := waistOpenSide_measurableSet _ lΓ _ p.property.1 p.property.2.1 _
  have hI : MeasurableSet (F '' S) := F.measurableEmbedding.measurableSet_image.mpr hS
  have hm := (measurePreserving_isometricQuotientHomeomorph h lΓ lΔ).measure_preimage
    hI.nullMeasurableSet
  rw [Set.preimage_image_eq S F.injective] at hm
  exact hm.symm

end WP.V5.Local.ConformalWitness.ScreenedFiniteCap
