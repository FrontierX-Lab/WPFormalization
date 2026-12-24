import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.OriginalPlanarCapRootCensus
import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.SourceFrameCap
import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.IntrinsicFrickeSaturation
import Papers.WP.Proof.Local.SurfaceRooting.SourceLaw

/-! The exact native screen census on a sampled WP frame uses the
original waist window at its physical area root. -/

noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal
universe u v w

namespace WP.V5.Local.ConformalWitness.ScreenedFiniteCap

open WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.Local.WordGraphBorel WP.V5.Local.BasedCarrier WP.V5.Local.FN WP.V5.Local.BorderedSource
open WP.V5.Local.SurfaceRooting WP.V5.Local.FrameRight WP.V5.Local.TupleIntegral
open WP.V5.Stage1 WP.V5.Local.AreaRootedClasses

open scoped Classical in
private def capRootWitnessCountAt (accepts : WaistSideRoot → Prop) (j : ℕ) (d L : ℝ)
    (Γ : SurfaceGroup) (z : ℍ) : ℝ≥0∞ :=
  ⨆ m : ℕ, if ∃ a : Fin m → PSL2, (∀ i, nativeOpenCapRootWaistAt accepts j d L z Γ (a i)) ∧
    Pairwise (fun i i' => ¬cuspConjugate Γ (a i) (a i')) then (m : ℝ≥0∞) else 0

set_option maxHeartbeats 1200000 in
-- Transporting the witnesses requires the isometric cusp and waist identifications.
open scoped Classical in
private theorem capRootWitnessCountAt_le_isometric
    (accepts : WaistSideRoot → Prop)
    (hAccept : ∀ (p : WaistSideRoot) (Δ : SurfaceGroup) (E : DeckIsometry)
      (h : IsometricDeckConjugacy p.val.1.1 Δ E),
        accepts p → accepts (isometricWaistSideRoot p Δ E h))
    (j : ℕ) (d L : ℝ) (Γ Δ : SurfaceGroup) (E : DeckIsometry) (hE : IsometricDeckConjugacy Γ Δ E)
    (lΓ : SL2Lift (Deck Γ)) (lΔ : SL2Lift (Deck Δ)) (z : ℍ) :
    capRootWitnessCountAt accepts j d L Γ z ≤ capRootWitnessCountAt accepts j d L Δ (E z) := by
  unfold capRootWitnessCountAt
  apply iSup_le
  intro m
  split_ifs with h
  · obtain ⟨a,ha,hDistinct⟩ := h
    have hRoots (i : Fin m) : ∃ hz : z ∉ translatedAxis Γ (a i),
        ∃ hPrim : IsPrimitiveIn Γ.val.group (a i),
          ∃ hAx : IsAxial (a i),
            let p : WaistSideRoot := ⟨((Γ,a i),z), hPrim.1, hAx, hz⟩
            hasSimpleWaistTrace Γ (a i) ∧ waistSeparates p ∧
              pslWaistLength (a i) ∈ Icc d L ∧
              (hasAtLeastCuspClasses (waistSideGroup p) (j+2) ∧
                ¬hasAtLeastCuspClasses (waistSideGroup p) (j+3)) ∧
              waistOpenSideArea Γ (a i) z = ENNReal.ofReal (2*Real.pi*((j : ℝ) + 1)) ∧
                accepts p := by
      obtain ⟨p,hp,hPrim,hSimple,hSep,hLen,hC,hArea,hPassed⟩ := ha i
      have hOff := p.property.2.2
      have hAx := p.property.2.1
      rw [hp] at hOff hAx hPrim
      have hP : p = (⟨((Γ,a i),z),hPrim.1,hAx,hOff⟩ : WaistSideRoot) := Subtype.ext hp
      rw [hP] at hSimple hSep hLen hC hArea hPassed
      exact ⟨hOff,hPrim,hAx,hSimple,hSep,hLen,hC,hArea,hPassed⟩
    choose hOff hPrim hAx hRoots using hRoots
    let p (i : Fin m) : WaistSideRoot := ⟨((Γ,a i),z),(hPrim i).1,hAx i,hOff i⟩
    let b (i : Fin m) : Deck Γ := ⟨a i,(hPrim i).1⟩
    let c (i : Fin m) : PSL2 := isometricDeckEquiv Γ Δ E hE (b i)
    have hC (i : Fin m) : nativeOpenCapRootWaistAt accepts j d L (E z) Δ (c i) := by
      obtain ⟨hSimple,hSep,hLen,hCusps,hArea,hPassed⟩ := hRoots i
      let q := isometricWaistSideRoot (p i) Δ E hE
      obtain ⟨_,_,hAreas,hCounts,hSeps⟩ :=
        actual_cap_side_geometry_isometric (p i) Δ E hE lΓ lΔ
      refine ⟨q,rfl,(primitive_isometricDeckEquiv_iff hE (b i)).mpr (hPrim i),
        (simple_isometricDeckEquiv_iff hE (b i) (hAx i)).mpr hSimple,
        hSeps.mpr hSep, ?_, ⟨(hCounts _).mpr hCusps.1, fun h => hCusps.2 ((hCounts _).mp h)⟩,
        hAreas.trans hArea, hAccept (p i) Δ E hE hPassed⟩
      change pslWaistLength (c i) ∈ Icc d L
      rw [show pslWaistLength (c i) = pslWaistLength (a i) from
        pslWaistLength_isometricDeckEquiv hE (b i) (hAx i)]
      exact hLen
    have hCDistinct : Pairwise (fun i i' => ¬cuspConjugate Δ (c i) (c i')) :=
      fun i i' hi hConj => hDistinct hi
        ((cuspConjugate_isometricDeckEquiv_iff hE (b i) (b i')).mp hConj)
    apply le_iSup_of_le m
    rw [ite_eq_left ⟨c,hC,hCDistinct⟩]
  · exact zero_le

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
  {H : HyperbolicCurveGeometry.{u, v, w} G} (A : AmbientRealization H)
  (hc : CompleteAmbient A) {SB : SourceBundle A hc} (W : ClassicalWPSource SB)
  {g n : ℕ} (hs : WP.Stable g n) (X : G.Moduli g n (fun _ => 0))

local notation "B₀" => A.model g n X
local notation "Γ₀" => SB.group g n hs X
local notation "l₀" => CoherentLift.chosenWPLift W g n hs X

set_option maxHeartbeats 1200000 in
-- The exact census transports the marked frame and its original lift in both directions.
open scoped Classical in
/-- The original framed WP sample counts the same finite planar windows
at its actual area-root, with the original intrinsic Fricke and depth tests. -/
theorem actual_wp_native_screened_frame_census
    {Q : CofiniteSurfaceGroup} {k : ℕ} (R : PeripheralSystem Q.val k)
    {Z : Set (Fin k)} (σ : Set (TotalModuli R Z))
    (j : ℕ) (d L t : ℝ) (f : PSL2)
    (hA : 2 * ENNReal.ofReal (2 * Real.pi * ((j : ℝ) + 1)) < area Γ₀ univ) :
    let accepts := fun p : WaistSideRoot =>
      groupInIntrinsicFrickeScreen R Z σ (waistSideGroup p) ∧ ¬waistSideDeepCusp p t
    nativeOpenCapRootCount accepts j d L (readFrameSurface Γ₀ (frameProjection Γ₀ f)) =
      (Fintype.card (OriginalAcceptedPlanarCapWindow A hc W hs X accepts j d L
        (f • UpperHalfPlane.I)) : ℝ≥0∞) := by
  let Δ := reframedSurface Γ₀ f
  let E := pslToIsometryHom f
  let hE := reframe_back_deck_conjugacy Γ₀ f
  obtain ⟨lΔ⟩ := CoherentLift.nonempty_conjugate_lift (Γ₀).val.group Δ.val.group f⁻¹
    (reframed_group_map Γ₀ f) l₀
  let accepts (p : WaistSideRoot) := groupInIntrinsicFrickeScreen R Z σ (waistSideGroup p) ∧
    ¬waistSideDeepCusp p t
  have hAccept (p : WaistSideRoot) (Λ : SurfaceGroup) (F : DeckIsometry)
      (h : IsometricDeckConjugacy p.val.1.1 Λ F) (hp : accepts p) :
      accepts (isometricWaistSideRoot p Λ F h) := by
    have hSide := waistSideGroup_isometricWaistSideRoot p Λ F h
    exact ⟨(groupInIntrinsicFrickeScreen_isometric_iff R Z σ _ _ F hSide).mp hp.1,
      fun h => hp.2 ((groupDeepCusp_isometricDeckConjugacy_iff hSide p.val.2 t).mp h)⟩
  change capRootWitnessCountAt accepts j d L Δ UpperHalfPlane.I = _
  have hBack :=
    capRootWitnessCountAt_le_isometric accepts hAccept j d L Δ Γ₀ E hE lΔ l₀ UpperHalfPlane.I
  have hForward := capRootWitnessCountAt_le_isometric accepts hAccept j d L Γ₀ Δ E.symm
    (isometricDeckConjugacy_symm hE) l₀ lΔ (E UpperHalfPlane.I)
  rw [IsometryEquiv.symm_apply_apply] at hForward
  exact (le_antisymm hBack hForward).trans
    (actual_native_cap_root_census A hc W hs X accepts j d L (E UpperHalfPlane.I) hA)

open scoped Classical in
/-- The finite census on the actual original quotient frame. Its equality
with the native root count proves independence of the chosen deck lift. -/
def originalScreenedFrameCapCensus
    {Q : CofiniteSurfaceGroup} {k : ℕ} (R : PeripheralSystem Q.val k)
    {Z : Set (Fin k)} (σ : Set (TotalModuli R Z))
    (j : ℕ) (d L t : ℝ) (f : FrameBundle Γ₀) : ℝ≥0∞ :=
  let accepts := fun p : WaistSideRoot =>
    groupInIntrinsicFrickeScreen R Z σ (waistSideGroup p) ∧ ¬waistSideDeepCusp p t
  Fintype.card (OriginalAcceptedPlanarCapWindow A hc W hs X accepts j d L
    (Quotient.out f • UpperHalfPlane.I))

end WP.V5.Local.ConformalWitness.ScreenedFiniteCap
