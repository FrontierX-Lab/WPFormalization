import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.IntrinsicFrickeSaturation
import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.FrickeRetainedRadius

/-! Saturating the Fricke test under physical reflection leaves the
original side geometry, cusp cutoff and retained radius in place. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

open Set Metric MeasureTheory
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Local.ConformalWitness.ScreenedFiniteCap

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.BasedCarrier WP.V5.Local.Joint
open WP.V5.Local.BorderedSource WP.V5.Local.FN WP.V5.Stage1 WP.V5.Local.WindowGroup
open WP.External.HyperbolicPacking

def reflectedWaistSideRoot (p : WaistSideRoot) : WaistSideRoot :=
  isometricWaistSideRoot p (reflectedSurface p.val.1.1) verticalReflectIsometry
    (reflectedSurface_deck_conjugacy p.val.1.1)

theorem reflectedWaistSideRoot_val (p : WaistSideRoot) :
    (reflectedWaistSideRoot p).val =
      ((reflectedSurface p.val.1.1,reflectingPSL p.val.1.2),verticalReflectIsometry p.val.2) := by
  let h := reflectedSurface_deck_conjugacy p.val.1.1
  let a : Deck p.val.1.1 := ⟨p.val.1.2,p.property.1⟩
  refine Prod.ext (Prod.ext rfl ?_) rfl
  exact pslToIsometryHom_injective
    ((isometricDeckEquiv_hom _ _ _ h a).trans (reflectingPSL_toIsometry p.val.1.2).symm)

theorem measurable_reflectedWaistSideRoot : Measurable reflectedWaistSideRoot := by
  have hP : Measurable (fun p : WaistSideRoot => p.val) := measurable_subtype_coe
  have hΓ := measurable_reflectedSurface.comp (measurable_fst.fst.comp hP)
  have hA := continuous_reflectingPSL.measurable.comp (measurable_snd.comp (measurable_fst.comp hP))
  have hX := verticalReflectIsometry.continuous.measurable.comp (measurable_snd.comp hP)
  have hM := (hΓ.prodMk hA).prodMk hX
  have h : Measurable (fun p : WaistSideRoot => (reflectedWaistSideRoot p).val) := by
    simpa only [reflectedWaistSideRoot_val,Function.comp_def] using hM
  have hEmbed : MeasurableEmbedding (fun p : WaistSideRoot => p.val) :=
    MeasurableEmbedding.subtype_coe measurableSet_waistSideRoot
  exact hEmbed.measurable_comp_iff.mp h

private theorem reflectedWaistSideRoot_side_group (p : WaistSideRoot) :
    waistSideGroup (reflectedWaistSideRoot p) = reflectedSurface (waistSideGroup p) := by
  let E := verticalReflectIsometry
  have h := waistSideGroup_isometricWaistSideRoot p (reflectedSurface p.val.1.1) E
    (reflectedSurface_deck_conjugacy p.val.1.1)
  have h' := reflectedSurface_deck_conjugacy (waistSideGroup p)
  apply Subtype.ext
  apply states_eq_of_groups_eq
  apply Subgroup.map_injective pslToIsometryHom_injective
  exact h.symm.trans h'

private def screenedWaistGeometry (k : ℕ) (d L t : ℝ) (p : WaistSideRoot) : Prop :=
  IsPrimitiveIn p.val.1.1.val.group p.val.1.2 ∧ hasSimpleWaistTrace p.val.1.1 p.val.1.2 ∧
    waistSeparates p ∧ pslWaistLength p.val.1.2 ∈ Icc d L ∧
    (hasAtLeastCuspClasses (waistSideGroup p) k ∧
      ¬hasAtLeastCuspClasses (waistSideGroup p) (k+1)) ∧
    waistOpenSideArea p.val.1.1 p.val.1.2 p.val.2 ≠ ⊤ ∧ ¬waistSideDeepCusp p t

private theorem screenedWaistGeometry_isometric
    (k : ℕ) (d L t : ℝ) (p : WaistSideRoot) (Δ : SurfaceGroup) (E : DeckIsometry)
    (h : IsometricDeckConjugacy p.val.1.1 Δ E)
    (l : SL2Lift (Deck p.val.1.1)) (lΔ : SL2Lift (Deck Δ)) :
    screenedWaistGeometry k d L t (isometricWaistSideRoot p Δ E h) ↔
      screenedWaistGeometry k d L t p := by
  let a : Deck p.val.1.1 := ⟨p.val.1.2,p.property.1⟩
  let q := isometricWaistSideRoot p Δ E h
  let b := isometricDeckEquiv p.val.1.1 Δ E h a
  have hW := waistSideGroup_isometricWaistSideRoot p Δ E h
  have hA := waistOpenSideArea_isometricWaistSideRoot p Δ E h l lΔ
  have hDepth := groupDeepCusp_isometricDeckConjugacy_iff hW p.val.2 t
  change IsPrimitiveIn Δ.val.group (b : PSL2) ∧ hasSimpleWaistTrace Δ (b : PSL2) ∧
    waistSeparates q ∧ pslWaistLength (b : PSL2) ∈ Icc d L ∧
    (hasAtLeastCuspClasses (waistSideGroup q) k ∧
      ¬hasAtLeastCuspClasses (waistSideGroup q) (k+1)) ∧
      waistOpenSideArea Δ (b : PSL2) (E p.val.2) ≠ ⊤ ∧ ¬groupDeepCusp (waistSideGroup q) (E p.val.2) t ↔ _
  change waistOpenSideArea Δ (b : PSL2) (E p.val.2) =
    waistOpenSideArea p.val.1.1 p.val.1.2 p.val.2 at hA
  rw [primitive_isometricDeckEquiv_iff h a,simple_isometricDeckEquiv_iff h a p.property.2.1,
    waistSeparates_isometricWaistSideRoot p Δ E h,pslWaistLength_isometricDeckEquiv h a p.property.2.1,
    hasAtLeastCuspClasses_isometricDeckConjugacy_iff hW k,
    hasAtLeastCuspClasses_isometricDeckConjugacy_iff hW (k+1),hA,hDepth]
  rfl

variable {R : CofiniteSurfaceGroup} {n : ℕ} (S : PeripheralSystem R.val n)
  (Z : Set (Fin n)) (σ : Set (TotalModuli S Z))

private theorem fricke_screened_side_split (k : ℕ) (d L t : ℝ) (p : WaistSideRoot) :
    frickeScreenedSide S Z σ k d L t p ↔
      screenedWaistGeometry k d L t p ∧ groupInFrickeScreen S Z σ (waistSideGroup p) :=
  ⟨fun ⟨hp,hs,hSep,hL,hC,hA,hF,hT⟩ => ⟨⟨hp,hs,hSep,hL,hC,hA,hT⟩,hF⟩,
    fun ⟨⟨hp,hs,hSep,hL,hC,hA,hT⟩,hF⟩ => ⟨hp,hs,hSep,hL,hC,hA,hF,hT⟩⟩

/-- The literal original side and cusp cutoff with the compact screen
tested intrinsically on its actual stabilizer group. -/
def intrinsicFrickeScreenedSide (k : ℕ) (d L t : ℝ) (p : WaistSideRoot) : Prop :=
  screenedWaistGeometry k d L t p ∧ groupInIntrinsicFrickeScreen S Z σ (waistSideGroup p)

/-- The intrinsic test is the original test on one of the two actual
marking orientations of this same physical side. -/
theorem intrinsicFrickeScreenedSide_iff_reflected (k : ℕ) (d L t : ℝ) (p : WaistSideRoot) :
    intrinsicFrickeScreenedSide S Z σ k d L t p ↔
      frickeScreenedSide S Z σ k d L t p ∨
      frickeScreenedSide S Z σ k d L t (reflectedWaistSideRoot p) := by
  let Γ := p.val.1.1
  let Δ := reflectedSurface Γ
  let l := CoherentLift.classicalLift Γ.val.group Γ.property.2
  let lΔ := CoherentLift.classicalLift Δ.val.group Δ.property.2
  have hGeom := screenedWaistGeometry_isometric k d L t p Δ verticalReflectIsometry
    (reflectedSurface_deck_conjugacy Γ) l lΔ
  change screenedWaistGeometry k d L t (reflectedWaistSideRoot p) ↔ _ at hGeom
  rw [fricke_screened_side_split,fricke_screened_side_split,hGeom,reflectedWaistSideRoot_side_group]
  change screenedWaistGeometry k d L t p ∧
    (groupInFrickeScreen S Z σ (waistSideGroup p) ∨
      groupInFrickeScreen S Z σ (reflectedSurface (waistSideGroup p))) ↔ _
  exact and_or_left

theorem intrinsicFrickeScreenedSide_isometric_iff
    (k : ℕ) (d L t : ℝ) (p : WaistSideRoot) (Δ : SurfaceGroup) (E : DeckIsometry)
    (h : IsometricDeckConjugacy p.val.1.1 Δ E)
    (l : SL2Lift (Deck p.val.1.1)) (lΔ : SL2Lift (Deck Δ)) :
    intrinsicFrickeScreenedSide S Z σ k d L t (isometricWaistSideRoot p Δ E h) ↔
      intrinsicFrickeScreenedSide S Z σ k d L t p := by
  let q := isometricWaistSideRoot p Δ E h
  exact and_congr (screenedWaistGeometry_isometric k d L t p Δ E h l lΔ)
    (groupInIntrinsicFrickeScreen_isometric_iff S Z σ (waistSideGroup q)
      (waistSideGroup p) E.symm (isometricDeckConjugacy_symm
        (waistSideGroup_isometricWaistSideRoot p Δ E h)))

theorem measurableSet_intrinsicFrickeScreenedSide
    {m : ℕ} (b : Fin m → Deck R.val) (hb : Subgroup.closure (range b) = ⊤)
    (hσ : MeasurableSet σ) (k : ℕ) (d L t : ℝ) :
    MeasurableSet {p : WaistSideRoot | intrinsicFrickeScreenedSide S Z σ k d L t p} := by
  have h := measurableSet_frickeScreenedSide S Z σ b hb hσ k d L t
  convert h.union (h.preimage measurable_reflectedWaistSideRoot) using 1
  ext p
  exact intrinsicFrickeScreenedSide_iff_reflected S Z σ k d L t p

private theorem quotient_distance_isometric_waist
    {Γ Δ : SurfaceGroup} {E : DeckIsometry} (h : IsometricDeckConjugacy Γ Δ E) (x y : ℍ) :
    quotientDistance Δ (projection Δ (E x)) (projection Δ (E y)) =
      quotientDistance Γ (projection Γ x) (projection Γ y) := by
  let e := isometricDeckEquiv Γ Δ E h
  have he : MulAction.orbit (Deck Δ) (E y) = E '' MulAction.orbit (Deck Γ) y := by
    ext z
    constructor
    · intro hz
      obtain ⟨b,rfl⟩ := MulAction.mem_orbit_iff.mp hz
      refine ⟨e.symm b • y,MulAction.mem_orbit_iff.mpr ⟨_,rfl⟩,?_⟩
      have hB := isometricDeckEquiv_action Γ Δ E h (e.symm b) y
      change E (e.symm b • y) = (e (e.symm b)) • E y at hB
      rwa [e.apply_symm_apply] at hB
    · rintro ⟨v,hv,rfl⟩
      obtain ⟨a,rfl⟩ := MulAction.mem_orbit_iff.mp hv
      exact MulAction.mem_orbit_iff.mpr ⟨e a,(isometricDeckEquiv_action Γ Δ E h a y).symm⟩
  change infDist (E x) (MulAction.orbit (Deck Δ) (E y)) =
    infDist x (MulAction.orbit (Deck Γ) y)
  rw [he,Metric.infDist_image E.isometry]

/-- A physical cap in the reflection-saturated compact screen has the
same retained-radius bound as the original compact screen. -/
theorem intrinsicFrickeScreenedSide_retained_bound (k : ℕ) (d L t D : ℝ)
    (hD : FrickeScreenRetainedBound S Z σ k d L t D) (p : WaistSideRoot)
    (hScreen : intrinsicFrickeScreenedSide S Z σ k d L t p) :
    ∀ z ∈ waistRetainedLift p t, quotientDistance (waistSideGroup p)
      (projection (waistSideGroup p) z) (projection (waistSideGroup p) p.val.2) ≤ D := by
  rcases (intrinsicFrickeScreenedSide_iff_reflected S Z σ k d L t p).mp hScreen with h | h
  · exact hD p h
  · let Δ := reflectedSurface p.val.1.1
    let E := verticalReflectIsometry
    let hJ := reflectedSurface_deck_conjugacy p.val.1.1
    let q := reflectedWaistSideRoot p
    have hW := waistSideGroup_isometricWaistSideRoot p Δ E hJ
    intro z hz
    have hzQ : E z ∈ waistRetainedLift q t := by
      refine ⟨?_,fun hDeep => hz.2 ((groupDeepCusp_isometricDeckConjugacy_iff hW z t).mp hDeep)⟩
      change E.toHomeomorph z ∈ closure (waistLiftSide (isometricWaistSideRoot p Δ E hJ))
      rw [waistLiftSide_isometricWaistSideRoot]
      change E.toHomeomorph z ∈ closure (E.toHomeomorph '' waistLiftSide p)
      rw [←E.toHomeomorph.image_closure]
      exact mem_image_of_mem _ hz.1
    have hQ := hD q h (E z) hzQ
    change quotientDistance (waistSideGroup q) (projection (waistSideGroup q) (E z))
      (projection (waistSideGroup q) (E p.val.2)) ≤ D at hQ
    have hW' : IsometricDeckConjugacy (waistSideGroup p) (waistSideGroup q) E := hW
    rwa [quotient_distance_isometric_waist hW' z p.val.2] at hQ

end WP.V5.Local.ConformalWitness.ScreenedFiniteCap
