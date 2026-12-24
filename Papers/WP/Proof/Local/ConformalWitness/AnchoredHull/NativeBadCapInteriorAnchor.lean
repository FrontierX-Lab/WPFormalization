import Papers.WP.Proof.Local.ConformalWitness.AnchoredHull.NativeBadCapAnchor
import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.RootFibreArea
import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.OriginalWaistSides
import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.NativeSideReconstruction
import Papers.WP.Proof.Spectral.CriticalMatching.LiteralCutTransplant.GoodPantsClassCount

/-! The original X.4 anchor can use interior-root screen counts. On each
actual surface the preimage of all original waist boundaries has zero area. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false
open Set MeasureTheory Metric
open scoped UpperHalfPlane MatrixGroups ENNReal NNReal
universe v

namespace WP.V5.Local.ConformalWitness.AnchoredHull

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Statements WP.V5.Stage1
open WP.V5.Task2.CriticalMoving.Joint
open WP.V5.Local.ConformalWitness.BadCapAnchor WP.V5.Local.ConformalWitness.BadCapMultiplicity
open WP.V5.Local.ConformalWitness.ShortNetwork WP.V5.Local.ConformalWitness.Neighborhoods
open WP.V5.Local.ConformalWitness.ScreenedFiniteCap
open WP.Geometry.HyperbolicModel.PrimitiveAxisBridge
open WP.V5.MeasuredGeometry WP.V5.Stage1.LiteralCutTransplant
open WP.V5.Local.BasedCarrier WP.V5.Local.WordGraphBorel

local instance anchorLiftDiscrete (Γ : SurfaceGroup) (l : SL2Lift (Deck Γ)) :
    DiscreteTopology l.group := CoherentLift.lift_discrete (Deck Γ) l
local instance anchorLiftFree (Γ : SurfaceGroup) (l : SL2Lift (Deck Γ)) :
    IsCancelSMul l.group ℍ := by
  let := CoherentLift.native_free_of_torsionFree (Deck Γ) Γ.property.2
  exact CoherentLift.lift_free (Deck Γ) l

private theorem actual_ae_avoids_waist_traces (Γ : SurfaceGroup) (l : SL2Lift (Deck Γ)) :
    ∀ᵐ q ∂area Γ, ∀ c : Classes.Primitive l.group,
      q ∉ liftHomeomorph Γ l '' Classes.trace l.group c := by
  let := nativeMetric Γ
  let : Countable l.group := Countable.of_equiv (Deck Γ) l.equivalence.symm.toEquiv
  let : Countable (DeckGroup l.group) := Countable.of_equiv l.group (deckEquiv l.group).toEquiv
  let f (c : Classes.Primitive l.group) := (Classes.representative l.group c).deck
  have hf : Function.Injective f := by
    intro c d he
    have h := (Classes.class_eq_iff l.group (Classes.representative l.group c)
      (Classes.representative l.group d)).mpr ⟨1, Or.inl (by simpa [f] using he.symm)⟩
    simpa only [Classes.class_representative] using h
  let := hf.countable
  apply ae_all_iff.mpr
  intro c
  rw [ae_iff]
  have hNull : area Γ {p : OrbitSurface Γ |
      infDist p (nativeLiftIsometry Γ l '' Classes.trace l.group c) ≤ 0} = 0 := by
    apply le_antisymm _ bot_le
    change area Γ {p : OrbitSurface Γ |
      infDist p (nativeLiftIsometry Γ l '' Classes.trace l.group c) ≤ 0} ≤ (0 : ℝ≥0∞)
    simpa only [Real.sinh_zero, mul_zero, ENNReal.ofReal_zero] using
      original_root_fibre_waist_area_le Γ l c 0
  refine measure_mono_null ?_ hNull
  intro q hq
  simp only [mem_ofPred_eq, not_not] at hq
  exact (infDist_zero_of_mem (show q ∈ nativeLiftIsometry Γ l '' Classes.trace l.group c from hq)).le

/-- A finite side of a simple waist is separated from another actual
open component whenever the original ambient area is infinite. -/
theorem actual_finite_waist_side_separates (p : WaistSideRoot)
    (l : SL2Lift (Deck p.val.1.1))
    (hPrim : IsPrimitiveIn p.val.1.1.val.group p.val.1.2)
    (hSimple : hasSimpleWaistTrace p.val.1.1 p.val.1.2)
    (hInfinite : area p.val.1.1 univ = ⊤)
    (hFinite : waistOpenSideArea p.val.1.1 p.val.1.2 p.val.2 ≠ ⊤) : waistSeparates p := by
  let Γ := p.val.1.1
  let a := p.val.1.2
  let x := p.val.2
  let T := projection Γ '' axisSet a
  let U := waistOpenSide Γ a x
  obtain ⟨c,hc,_,_,_⟩ := exists_SL_class_of_native_simple_waist Γ l a hPrim p.property.2.1 hSimple
  let e := liftHomeomorph Γ l
  have hTrace : e '' Classes.trace l.group c = T := by
    rw [hc,image_image]
    rfl
  have hAvoid : ∀ᵐ q ∂area Γ, q ∉ T :=
    (actual_ae_avoids_waist_traces Γ l).mono fun q hq => hTrace ▸ hq c
  have hNull : area Γ T = 0 := by
    have he : {q : OrbitSurface Γ | ¬ q ∉ T} = T := by ext q; simp
    simpa only [he] using ae_iff.mp hAvoid
  have hU : area Γ U ≠ ⊤ := by
    rwa [← waistOpenSideArea_eq_area Γ l a hPrim.1 p.property.2.1 x]
  have hOut : ∃ q ∉ T, q ∉ U := by
    by_contra! h
    have hCompl := (measure_mono (μ := area Γ) (show Tᶜ ⊆ U from h)).trans_lt hU.lt_top
    have hWhole := (measure_union_le (μ := area Γ) T Tᶜ).trans_lt
      (ENNReal.add_lt_top.mpr ⟨by rw [hNull]; exact ENNReal.zero_lt_top, hCompl⟩)
    rw [union_compl_self, hInfinite] at hWhole
    exact (lt_irrefl _) hWhole
  obtain ⟨q,hq,hqU⟩ := hOut
  apply (waistSeparates_iff_actual_other_component p l).mpr
  refine ⟨q,hq,fun he => hqU ?_⟩
  change U = connectedComponentIn Tᶜ q at he
  rw [he]
  exact mem_connectedComponentIn hq

/-- Every actual axial waist has strictly positive period. -/
theorem actual_psl_waist_length_pos (a : PSL2) (ha : IsAxial a) :
    0 < pslWaistLength a := by
  obtain ⟨f,hf,L,hL,hTranslate⟩ := ha
  rwa [pslWaistLength_eq_period a f hf L hL hTranslate]

/-- A physical point on no actual simple waist counts the closed bad caps
and the interior bad caps with exactly the same multiplicity. -/
theorem actual_native_bad_cap_multiplicity_eq_interior_at_point
    (Γ : SurfaceGroup) (l : SL2Lift (Deck Γ)) (h : ℝ) (q : OrbitSurface Γ)
    (hq : ∀ c : Classes.Primitive l.group,
      InjOn (WP.Geometry.HyperbolicModel.OrbitSurface.projection l.group ∘
        (Classes.representative l.group c).axis) (Ico 0 (Classes.length l.group c)) →
      q ∉ liftHomeomorph Γ l '' Classes.trace l.group c) :
    capMultiplicity Γ (nativePSLBadGeodesicCaps Γ l h) q =
      (({C ∈ nativePSLBadGeodesicCaps Γ l h | q ∈ interior C}.encard : ℕ∞) : ℝ≥0∞) := by
  classical
  unfold capMultiplicity
  congr 2
  ext S
  refine ⟨?_, fun hS => ⟨hS.1, interior_subset hS.2⟩⟩
  rintro ⟨⟨C,hC,rfl⟩,hMem⟩
  refine ⟨⟨C,hC,rfl⟩,?_⟩
  obtain ⟨c,hs,z,_,_,hFront⟩ := hC.2.2
  let e := liftHomeomorph Γ l
  have hFront' : frontier (e '' C) = e '' Classes.trace l.group c := by
    rw [← hFront, e.image_eq_preimage_symm, e.image_eq_preimage_symm, e.symm.preimage_frontier]
  by_contra hNo
  exact hq c hs (hFront' ▸ (show q ∈ frontier (e '' C) from
    ⟨subset_closure hMem, hNo⟩))

/-- The root-waist null event identifies the original closed and interior
multiplicities at the actual sampled root. -/
theorem actual_native_bad_cap_multiplicity_eq_interior_at_root
    (Γ : SurfaceGroup) (l : SL2Lift (Deck Γ)) (h : ℝ)
    (hRoot : ∀ a : PSL2, IsPrimitiveIn Γ.val.group a → IsAxial a →
      hasSimpleWaistTrace Γ a → UpperHalfPlane.I ∉ translatedAxis Γ a) :
    capMultiplicity Γ (nativePSLBadGeodesicCaps Γ l h) (root Γ) =
      (({C ∈ nativePSLBadGeodesicCaps Γ l h | root Γ ∈ interior C}.encard : ℕ∞) : ℝ≥0∞) := by
  apply actual_native_bad_cap_multiplicity_eq_interior_at_point Γ l h (root Γ)
  intro c hs
  obtain ⟨a,ha⟩ := nativeAxialClass_surjective Γ l c
  have hS := (nativeAxialClass_simple_iff Γ l a).mpr (ha.symm ▸ hs)
  have hOff := hRoot a.val a.property.1 a.property.2 hS
  have hc : Classes.trace l.group c =
      WP.Geometry.HyperbolicModel.OrbitSurface.projection l.group '' axisSet a.val :=
    ha ▸ nativeAxialClass_trace Γ l a
  have hI := (projection_avoids_original_trace_iff Γ l a.val c hc UpperHalfPlane.I).mpr hOff
  let e := liftHomeomorph Γ l
  change e (WP.Geometry.HyperbolicModel.OrbitSurface.projection l.group UpperHalfPlane.I) ∉
    e '' Classes.trace l.group c
  rwa [e.injective.mem_set_image]

/-- Physical-area roots count the original closed bad caps and their
interior-rooted versions with exactly the same multiplicity. -/
theorem actual_native_bad_cap_multiplicity_eq_interior_ae
    (Γ : SurfaceGroup) (l : SL2Lift (Deck Γ)) (h : ℝ) :
    ∀ᵐ q ∂area Γ, capMultiplicity Γ (nativePSLBadGeodesicCaps Γ l h) q =
      (({C ∈ nativePSLBadGeodesicCaps Γ l h | q ∈ interior C}.encard : ℕ∞) : ℝ≥0∞) := by
  filter_upwards [actual_ae_avoids_waist_traces Γ l] with q hq
  exact actual_native_bad_cap_multiplicity_eq_interior_at_point Γ l h q (fun c _ => hq c)

/-- The actual X.4 anchor needs dominance only where the physical root
is interior to the cap. Root-on-waist events have zero physical area. -/
theorem actual_native_bad_cap_anchor_of_ae_interior_screen_bound
    (P : WP.PsiTheory) (G : WP.External.WeilPeterssonGeometry.{0,v} P)
    (C : QuotientClassicalGeometry) (η : Measure SurfaceGroup) (hη : IsSurfaceIRS η)
    (lifts : ∀ Γ : SurfaceGroup, SL2Lift (Deck Γ))
    (lam : ℝ) (hlam : 0 < lam) (h : ℝ) (hh : 0 < h)
    (hH : h ≤ capSubcriticalExponent lam / (4 * Real.pi))
    (r : ℕ → ℕ → ℝ≥0) (N : ℕ → ℕ → CompactGHP → ℕ)
    (hN : ∀ j i, Measurable (N j i))
    (hMono : ∀ᵐ Γ ∂η, ∀ j, Monotone (fun i =>
      (N j i (quotientBall C Γ (r j i)) : ℝ≥0∞)))
    (hBound : ∀ᵐ Γ ∂η, ∀ᵐ q ∂area Γ,
      (({K ∈ nativePSLBadGeodesicCaps Γ (lifts Γ) h | q ∈ interior K}.encard : ℕ∞) : ℝ≥0∞) ≤
        ∑' j, ⨆ i, (N j i (quotientBallAt C Γ q (r j i)) : ℝ≥0∞))
    (hMean : ∀ j i, (∫⁻ Γ, (N j i (quotientBall C Γ (r j i)) : ℝ≥0∞) ∂η) ≤
      ENNReal.ofReal (localFiniteCapArea j *
        ∫ L in 0..(h * localFiniteCapArea j), localCapWaistDensity P G lam j L)) :
    ∀ᵐ Γ ∂η, ∀ Y : Set (WP.Geometry.HyperbolicModel.OrbitSurface (lifts Γ).group),
      let μ := WP.Geometry.HyperbolicModel.OrbitSurface.area (lifts Γ).group
      μ Y ≠ 0 → sSup (μ '' {E ∈ nativeBadGeodesicCaps (lifts Γ).group h | Y ⊆ E}) < ⊤ := by
  have hDom : ∀ᵐ Γ ∂η, ∀ᵐ q ∂area Γ,
      capMultiplicity Γ (nativePSLBadGeodesicCaps Γ (lifts Γ) h) q ≤
        ∑' j, ⨆ i, (N j i (quotientBallAt C Γ q (r j i)) : ℝ≥0∞) := by
    filter_upwards [hBound] with Γ hΓ
    filter_upwards [hΓ, actual_native_bad_cap_multiplicity_eq_interior_ae Γ (lifts Γ) h] with q hq hEq
    exact hEq ▸ hq
  have hA := actual_bad_cap_anchor_of_ae_physical_point_screen_bound P G C η hη lam hlam h hh hH
    (fun Γ => nativePSLBadGeodesicCaps Γ (lifts Γ) h)
    (fun Γ => nativePSLBadGeodesicCaps_finite_area Γ (lifts Γ) (C.geometry Γ) h)
    r N hN hMono hDom hMean
  filter_upwards [hA] with Γ hΓ
  exact native_bad_geodesic_cap_anchor_of_PSL Γ (lifts Γ) (C.geometry Γ) h
    (fun E hE => (hΓ E hE).2)

end WP.V5.Local.ConformalWitness.AnchoredHull
