import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.OriginalPlanarCapFibres
import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.SourceFrameCap
import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.IntrinsicFrickeRootCount
import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.IntrinsicFrickeArea

/-! The X.3 retained-cap representatives on one actual frame inject into
the same original physical one-waist WP fibres, with no multiplicity loss. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal BigOperators
universe u v w

namespace WP.V5.Local.ConformalWitness.ScreenedFiniteCap

open WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.BasedCarrier WP.V5.Local.Joint
open WP.V5.Local.WPSource WP.V5.Local.BorderedSource WP.V5.Local.BorderedWP
open WP.V5.Local.SurfaceRooting WP.V5.Local.FrameRight WP.V5.Local.TupleIntegral
open WP.V5.Local.WordGraphBorel WP.V5.Local.AreaRootedClasses WP.V5.Local.FN
open WP.V5.Local.ConformalWitness.RootedGeodesics
open WP.V5.Stage1 WP.V5.Stage1.TrueCutRecording WP.V5.Stage1.LiteralCutTransplant
open WP.Geometry.HyperbolicModel.PrimitiveAxisBridge

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} (A : AmbientRealization H)
  (hc : CompleteAmbient A) {SB : SourceBundle A hc} (W0 : ClassicalWPSource SB)
  {g n : ℕ} (hs : WP.Stable g n) (X : G.Moduli g n (fun _ => 0))

local notation "B₀" => A.model g n X
local notation "Γ₀" => SB.group g n hs X
local notation "l₀" => CoherentLift.chosenSourceLift (BorderedGeometry.surface B₀)
local instance : DiscreteTopology (l₀).group := CoherentLift.source_lift_discrete (B₀).surface l₀
local instance : IsCancelSMul (l₀).group ℍ := CoherentLift.source_lift_free (B₀).surface l₀

/-- A full deck isometry sends every distinct reference waist in the
fixed-area rooted count to a different original physical source fibre. -/
theorem original_wp_planar_fibre_sum_ge_distinct_caps
    (j : ℕ) (L : ℝ) {m : ℕ} {Δ : SurfaceGroup} {E : DeckIsometry}
    (hE : IsometricDeckConjugacy Δ Γ₀ E) (l : SL2Lift (Deck Δ))
    (a : Fin m → PSL2)
    (hSide : ∀ i, a i ∈ Δ.val.group ∧ IsAxial (a i) ∧
      UpperHalfPlane.I ∉ translatedAxis Δ (a i))
    (hCap : ∀ i, let p : WaistSideRoot := ⟨((Δ,a i),UpperHalfPlane.I),hSide i⟩
      IsPrimitiveIn Δ.val.group (a i) ∧ hasSimpleWaistTrace Δ (a i) ∧
      pslWaistLength (a i) ≤ L ∧
      waistOpenSideArea Δ (a i) UpperHalfPlane.I =
        ENNReal.ofReal (2 * Real.pi * ((j : ℝ) + 1)) ∧
      hasAtLeastCuspClasses (waistSideGroup p) (j+2) ∧
        ¬ hasAtLeastCuspClasses (waistSideGroup p) (j+3))
    (hDistinct : Pairwise fun i i' => ¬ cuspConjugate Δ (a i) (a i')) :
    (m : ℝ≥0∞) ≤ ∑' s : OriginalPlanarCapWindow A hc W0 hs X j L,
      (originalPlanarCapFibre A hc W0 hs X j L s).indicator (fun _ => (1 : ℝ≥0∞))
        (projection Γ₀ (E UpperHalfPlane.I)) := by
  classical
  let p (i : Fin m) : WaistSideRoot := ⟨((Δ,a i),UpperHalfPlane.I),hSide i⟩
  let d (i : Fin m) : Deck Δ := ⟨a i,(hSide i).1⟩
  let q (i : Fin m) := isometricWaistSideRoot (p i) Γ₀ E hE
  let hPrim (i : Fin m) : IsPrimitiveIn (Γ₀).val.group (q i).val.1.2 :=
    (primitive_isometricDeckEquiv_iff hE (d i)).mpr (hCap i).1
  let a₀ (i : Fin m) : NativeAxialPrimitive Γ₀ :=
    ⟨(q i).val.1.2,hPrim i,(q i).property.2.1⟩
  have hEntry (i : Fin m) :
      ∃ s : OriginalPlanarCapWindow A hc W0 hs X j L,
        nativeTuple B₀ (hc g n X) l₀ s.val 0 = nativeAxialClass Γ₀ l₀ (a₀ i) ∧
        projection Γ₀ (E UpperHalfPlane.I) ∈ originalPlanarCapFibre A hc W0 hs X j L s := by
    obtain ⟨_,hSimple,hLength,hArea,hCusps,hNext⟩ := hCap i
    have hs' : hasSimpleWaistTrace Γ₀ (a₀ i).val :=
      (simple_isometricDeckEquiv_iff hE (d i) (hSide i).2.1).mpr hSimple
    have hl' : pslWaistLength (a₀ i).val ≤ L :=
      (pslWaistLength_isometricDeckEquiv hE (d i) (hSide i).2.1).trans_le hLength
    obtain ⟨_,_,hArea',hCusps',_⟩ := actual_cap_side_geometry_isometric
      (p i) Γ₀ E hE l l₀
    exact original_wp_cap_mem_planar_fibre A hc W0 hs X (a₀ i) (E UpperHalfPlane.I)
      (q i).property.2.2 hs' j L hl' (hArea'.trans hArea)
      ⟨(hCusps' (j+2)).mpr hCusps,fun h => hNext ((hCusps' (j+3)).mp h)⟩
  choose s hClass hRoot using hEntry
  have hInj : Function.Injective s := by
    intro i i' he
    by_contra hh
    apply hDistinct hh
    apply (cuspConjugate_isometricDeckEquiv_iff hE (d i) (d i')).mp
    apply (nativeAxialClass_eq_iff Γ₀ l₀ (a₀ i) (a₀ i')).mp
    exact (hClass i).symm.trans (he.symm ▸ hClass i')
  let F (s : OriginalPlanarCapWindow A hc W0 hs X j L) : ℝ≥0∞ :=
    (originalPlanarCapFibre A hc W0 hs X j L s).indicator (fun _ => (1 : ℝ≥0∞))
      (projection Γ₀ (E UpperHalfPlane.I))
  change (m : ℝ≥0∞) ≤ ∑' s, F s
  calc
    _ = ∑ i : Fin m, F (s i) := by
      have hOne (i : Fin m) : F (s i) = 1 := indicator_of_mem (hRoot i) _
      simp only [hOne, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_one]
    _ = ∑ s' ∈ Finset.univ.image s, F s' := (Finset.sum_image hInj.injOn).symm
    _ ≤ _ := by
      rw [tsum_fintype]
      exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)

/-- The original X.3 root-in-cap count on each real source frame is
dominated by the indicators of the original physical WP cap fibres. -/
theorem original_wp_frame_fricke_count_le_planar_fibres
    (j : ℕ) {hRef : WP.Stable 0 (j+3)} (ref : ClassicalWPTypeSource SB 0 (j+3) hRef)
    (Z : Set (Fin (j+3))) (σ : Set (TotalModuli ref.referencePeripheral Z))
    (f : FrameBundle Γ₀) (d L t B : ℝ) :
    (rootFrickeScreenedWaistCount ref.referencePeripheral Z σ (j+2) d L t B
      (readFrameSurface Γ₀ f) : ℝ≥0∞) ≤
      ∑' s : OriginalPlanarCapWindow A hc W0 hs X j L,
        (originalPlanarCapFibre A hc W0 hs X j L s).indicator (fun _ => (1 : ℝ≥0∞))
          (frameBase Γ₀ f) := by
  obtain ⟨b,rfl⟩ := (Quotient.mk_surjective : Function.Surjective (frameProjection Γ₀)) f
  let Δ := reframedSurface Γ₀ b
  let m := rootFrickeScreenedWaistCount ref.referencePeripheral Z σ (j+2) d L t B Δ
  have hm : hasAtLeastRootFrickeScreenedWaists ref.referencePeripheral Z σ (j+2) d L t B Δ m :=
    (le_rootFrickeScreenedWaistCount_iff ref.referencePeripheral Z σ (j+2) d L t B Δ m).mp le_rfl
  obtain ⟨a,ha,hDistinct⟩ := hm
  have hSide (i : Fin m) :
      a i ∈ Δ.val.group ∧ IsAxial (a i) ∧ UpperHalfPlane.I ∉ translatedAxis Δ (a i) := by
    obtain ⟨_,p,hp,_⟩ := ha i
    have h := p.property
    change p.val.1.2 ∈ p.val.1.1.val.group ∧ IsAxial p.val.1.2 ∧
      p.val.2 ∉ translatedAxis p.val.1.1 p.val.1.2 at h
    rwa [hp] at h
  let p (i : Fin m) : WaistSideRoot := ⟨((Δ,a i),UpperHalfPlane.I),hSide i⟩
  have hScreen (i : Fin m) : frickeScreenedSide ref.referencePeripheral Z σ (j+2) d L t (p i) := by
    obtain ⟨_,q,hq,hS⟩ := ha i
    exact (Subtype.ext hq : q = p i) ▸ hS
  obtain ⟨l⟩ := CoherentLift.nonempty_conjugate_lift (Γ₀).val.group Δ.val.group b⁻¹
    (reframed_group_map Γ₀ b) l₀
  let hE := reframe_back_deck_conjugacy Γ₀ b
  change (m : ℝ≥0∞) ≤ ∑' s : OriginalPlanarCapWindow A hc W0 hs X j L,
    (originalPlanarCapFibre A hc W0 hs X j L s).indicator (fun _ => (1 : ℝ≥0∞))
      (projection Γ₀ (b • UpperHalfPlane.I))
  apply original_wp_planar_fibre_sum_ge_distinct_caps A hc W0 hs X j L
    hE l a hSide _ hDistinct
  intro i
  obtain ⟨_,hArea,_⟩ := actual_fricke_screened_cap_area_and_boundary ref σ
    (p i) l (waistSideInheritedLift (p i) l) (j+2) d L t (hScreen i)
  have hExact : waistOpenSideArea Δ (a i) UpperHalfPlane.I =
      ENNReal.ofReal (2 * Real.pi * ((j : ℝ) + 1)) := by
    change waistOpenSideArea Δ (a i) UpperHalfPlane.I = _ at hArea
    rw [hArea]
    congr 1
    push_cast
    ring
  exact ⟨(hScreen i).1,(hScreen i).2.1,(hScreen i).2.2.2.1.2,hExact,
    by simpa [Nat.add_assoc] using (hScreen i).2.2.2.2.1⟩

/-- Reflection saturates the geometric screen before counting. Each
intrinsic unoriented class contributes at most one to its physical WP fibre. -/
theorem original_wp_frame_intrinsic_fricke_count_le_planar_fibres
    (j : ℕ) {hRef : WP.Stable 0 (j+3)} (ref : ClassicalWPTypeSource SB 0 (j+3) hRef)
    (Z : Set (Fin (j+3))) (σ : Set (TotalModuli ref.referencePeripheral Z))
    (f : FrameBundle Γ₀) (d L t B : ℝ) :
    (intrinsicRootFrickeWaistCount ref.referencePeripheral Z σ (j+2) d L t B
      (readFrameSurface Γ₀ f) : ℝ≥0∞) ≤
      ∑' s : OriginalPlanarCapWindow A hc W0 hs X j L,
        (originalPlanarCapFibre A hc W0 hs X j L s).indicator (fun _ => (1 : ℝ≥0∞))
          (frameBase Γ₀ f) := by
  obtain ⟨b,rfl⟩ := (Quotient.mk_surjective : Function.Surjective (frameProjection Γ₀)) f
  let Δ := reframedSurface Γ₀ b
  let m := intrinsicRootFrickeWaistCount ref.referencePeripheral Z σ (j+2) d L t B Δ
  have hm : hasAtLeastIntrinsicRootFrickeWaists ref.referencePeripheral Z σ (j+2) d L t B Δ m :=
    (le_intrinsicRootFrickeWaistCount_iff ref.referencePeripheral Z σ (j+2) d L t B Δ m).mp le_rfl
  obtain ⟨a,ha,hDistinct⟩ := hm
  have hSide (i : Fin m) :
      a i ∈ Δ.val.group ∧ IsAxial (a i) ∧ UpperHalfPlane.I ∉ translatedAxis Δ (a i) := by
    obtain ⟨_,p,hp,_⟩ := ha i
    have h := p.property
    change p.val.1.2 ∈ p.val.1.1.val.group ∧ IsAxial p.val.1.2 ∧
      p.val.2 ∉ translatedAxis p.val.1.1 p.val.1.2 at h
    rwa [hp] at h
  let p (i : Fin m) : WaistSideRoot := ⟨((Δ,a i),UpperHalfPlane.I),hSide i⟩
  have hScreen (i : Fin m) : intrinsicFrickeScreenedSide ref.referencePeripheral Z σ (j+2) d L t (p i) := by
    obtain ⟨_,q,hq,hS⟩ := ha i
    exact (Subtype.ext hq : q = p i) ▸ hS
  obtain ⟨l⟩ := CoherentLift.nonempty_conjugate_lift (Γ₀).val.group Δ.val.group b⁻¹
    (reframed_group_map Γ₀ b) l₀
  let hE := reframe_back_deck_conjugacy Γ₀ b
  change (m : ℝ≥0∞) ≤ ∑' s : OriginalPlanarCapWindow A hc W0 hs X j L,
    (originalPlanarCapFibre A hc W0 hs X j L s).indicator (fun _ => (1 : ℝ≥0∞))
      (projection Γ₀ (b • UpperHalfPlane.I))
  apply original_wp_planar_fibre_sum_ge_distinct_caps A hc W0 hs X j L
    hE l a hSide _ hDistinct
  intro i
  have hA := actual_intrinsic_fricke_screen_side_area j ref Z σ (p i) l d L t (hScreen i)
  exact ⟨(hScreen i).1.1,(hScreen i).1.2.1,(hScreen i).1.2.2.2.1.2,hA,
    by simpa [Nat.add_assoc] using (hScreen i).1.2.2.2.2.1⟩

end WP.V5.Local.ConformalWitness.ScreenedFiniteCap
