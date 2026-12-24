import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.OriginalPhysicalCapDepthFibre
import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.NativeRootedCapOmission
import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.OriginalPlanarCapFibres
import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.SourceFrameCap

/-! The native depth-omitted root count on the same original WP source. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false

open Set MeasureTheory
open scoped Classical BigOperators MatrixGroups UpperHalfPlane ENNReal
universe u v w

namespace WP.V5.Local.ConformalWitness.ScreenedFiniteCap

open WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource WP.V5.Local.Joint
open WP.V5.Local.AreaRootedClasses WP.V5.Local.BasedCarrier WP.V5.Local.TupleIntegral
open WP.V5.Local.SurfaceRooting WP.V5.Local.FrameRight WP.V5.Local.WordGraphBorel WP.V5.Local.WindowGroup WP.V5.RawFibre
open WP.V5.Local.ConformalWitness.CuspDiskFamily
open WP.V5.Stage1 WP.V5.Stage1.LiteralCutTransplant WP.V5.Stage1.TrueCutRecording
open WP.Geometry.HyperbolicModel.PrimitiveAxisBridge
open WP.V5.Local.ParabolicMean WP.V5.Local.ConformalWitness.BadCapMultiplicity

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} (A : AmbientRealization H)
  (hc : CompleteAmbient A) {SB : SourceBundle A hc} (W : ClassicalWPSource SB)
  {g n : ℕ} (hs : WP.Stable g n) (X : G.Moduli g n (fun _ => 0))

local notation "B₀" => A.model g n X
local notation "Γ₀" => SB.group g n hs X
local notation "l₀" => CoherentLift.chosenSourceLift (BorderedGeometry.surface B₀)
local instance : DiscreteTopology (l₀).group := CoherentLift.source_lift_discrete (B₀).surface l₀
local instance : IsCancelSMul (l₀).group ℍ := CoherentLift.source_lift_free (B₀).surface l₀

/-- Only the Borel envelope of the physical cap root fibre is used for
integration. It has exactly that fibre's original ambient area. -/
def originalWpCapDepthFibre (j : ℕ) (L t : ℝ)
    (s : OriginalPlanarCapWindow A hc W hs X j L) : Set (OrbitSurface Γ₀) :=
  toMeasurable (area Γ₀) (originalPlanarCapDepthFibre Γ₀ l₀
    (nativeTuple B₀ (hc g n X) l₀ s.val 0) j t)

theorem measurableSet_originalWpCapDepthFibre (j : ℕ) (L t : ℝ)
    (s : OriginalPlanarCapWindow A hc W hs X j L) :
    MeasurableSet (originalWpCapDepthFibre A hc W hs X j L t s) :=
  measurableSet_toMeasurable _ _

/-- The exact physical coefficient for each original selected waist. -/
theorem originalWpCapDepthFibre_area_le (j : ℕ) (L t : ℝ)
    (s : OriginalPlanarCapWindow A hc W hs X j L)
    (hBig : 2*ENNReal.ofReal (localFiniteCapArea j) < ENNReal.ofReal (physicalArea g n))
    (ht : Real.arsinh (Real.exp (-t) / 2) ≤ 1 / 4) :
    area Γ₀ (originalWpCapDepthFibre A hc W hs X j L t s) ≤
      ENNReal.ofReal (((j : ℝ)+2) * Real.exp (-t)) := by
  rw [originalWpCapDepthFibre,measure_toMeasurable]
  apply originalPlanarCapDepthFibre_area_le Γ₀ l₀ (nativeTuple B₀ (hc g n X) l₀ s.val 0) j
    (CoherentLift.source_lift_finite_area (B₀).surface (hc g n X) l₀) _ _ ht
  rw [SB.actualArea,←two_mul]
  exact hBig

/-- Distinct literal omitted cap waists give distinct actual original
root fibres after reading the same physical base frame. -/
theorem actual_wp_frame_depth_root_count_le (j : ℕ) (d L t : ℝ)
    (f : FrameBundle Γ₀) :
    nativeOpenCapRootCount (fun p => waistSideDeepCusp p t) j d L (readFrameSurface Γ₀ f) ≤
      ∑' s : OriginalPlanarCapWindow A hc W hs X j L,
        (originalWpCapDepthFibre A hc W hs X j L t s).indicator (fun _ => (1 : ℝ≥0∞)) (frameBase Γ₀ f) := by
  obtain ⟨b,rfl⟩ := (Quotient.mk_surjective : Function.Surjective (frameProjection Γ₀)) f
  let Γ := Γ₀
  let Δ := reframedSurface Γ b
  let z : ℍ := b • UpperHalfPlane.I
  let E := pslToIsometryHom b
  let hE := reframe_back_deck_conjugacy Γ b
  obtain ⟨l⟩ := CoherentLift.nonempty_conjugate_lift Γ.val.group Δ.val.group b⁻¹
    (reframed_group_map Γ b) l₀
  let V := OriginalPlanarCapWindow A hc W hs X j L
  let F (s : V) : ℝ≥0∞ :=
    (originalWpCapDepthFibre A hc W hs X j L t s).indicator (fun _ => 1) (projection Γ z)
  change nativeOpenCapRootCount (fun p => waistSideDeepCusp p t) j d L Δ ≤ ∑' s : V, F s
  unfold nativeOpenCapRootCount
  apply iSup_le
  intro m
  split_ifs with hm
  · obtain ⟨a,ha,hDistinct⟩ := hm
    choose p hp using ha
    have hDeck (i : Fin m) : a i ∈ Δ.val.group ∧ IsAxial (a i) ∧ UpperHalfPlane.I ∉ translatedAxis Δ (a i) := by
      have h := (p i).property
      change (p i).val.1.2 ∈ (p i).val.1.1.val.group ∧ IsAxial (p i).val.1.2 ∧
        (p i).val.2 ∉ translatedAxis (p i).val.1.1 (p i).val.1.2 at h
      rwa [(hp i).1] at h
    let p₀ (i : Fin m) : WaistSideRoot := ⟨((Δ,a i),UpperHalfPlane.I),hDeck i⟩
    let q (i : Fin m) := isometricWaistSideRoot (p₀ i) Γ E hE
    let a₀ (i : Fin m) : Deck Δ := ⟨a i,(hDeck i).1⟩
    have hp₀ (i : Fin m) : p i = p₀ i := Subtype.ext (hp i).1
    have hPrim (i : Fin m) : IsPrimitiveIn Δ.val.group (a i) := by
      have h := (hp i).2.1
      rwa [(hp i).1] at h
    let c (i : Fin m) : NativeAxialPrimitive Γ :=
      ⟨(q i).val.1.2,(primitive_isometricDeckEquiv_iff hE (a₀ i)).mpr (hPrim i),(q i).property.2.1⟩
    have hEntry (i : Fin m) : ∃ s : V,
        nativeTuple B₀ (hc g n X) l₀ s.val 0 = nativeAxialClass Γ l₀ (c i) ∧ F s = 1 := by
      have h : IsPrimitiveIn (p₀ i).val.1.1.val.group (p₀ i).val.1.2 ∧ _ := hp₀ i ▸ (hp i).2
      obtain ⟨_,hSimple,_,hLen,hC,hArea,hDepth⟩ := h
      obtain ⟨_,_,hArea',hC',_⟩ := actual_cap_side_geometry_isometric (p₀ i) Γ E hE l l₀
      have hDepth' := (groupDeepCusp_isometricDeckConjugacy_iff
        (waistSideGroup_isometricWaistSideRoot (p₀ i) Γ E hE) UpperHalfPlane.I t).mpr hDepth
      have hs' : hasSimpleWaistTrace Γ (c i).val :=
        (simple_isometricDeckEquiv_iff hE (a₀ i) (hDeck i).2.1).mpr hSimple
      have hL' : pslWaistLength (c i).val ≤ L :=
        (pslWaistLength_isometricDeckEquiv hE (a₀ i) (hDeck i).2.1).trans_le hLen.2
      have hA' := hArea'.trans hArea
      have hC'' : hasAtLeastCuspClasses (waistSideGroup (q i)) (j+2) ∧
          ¬hasAtLeastCuspClasses (waistSideGroup (q i)) (j+3) :=
        ⟨(hC' (j+2)).mpr hC.1,fun h => hC.2 ((hC' (j+3)).mp h)⟩
      obtain ⟨s,hClass,_⟩ := original_wp_cap_mem_planar_fibre A hc W hs X (c i) z
        (q i).property.2.2 hs' j L hL' hA' hC''
      refine ⟨s,hClass,indicator_of_mem ?_ _⟩
      apply subset_toMeasurable (area Γ) _
      exact ⟨c i,z,(q i).property.2.2,hClass.symm,hs',hA',hC'',hDepth',rfl⟩
    choose s hClass hOne using hEntry
    have hInj : Function.Injective s := by
      intro i i' he
      by_contra hneq
      apply hDistinct hneq
      apply (cuspConjugate_isometricDeckEquiv_iff hE (a₀ i) (a₀ i')).mp
      apply (nativeAxialClass_eq_iff Γ l₀ (c i) (c i')).mp
      exact (hClass i).symm.trans (he.symm ▸ hClass i')
    calc
      _ = ∑ i : Fin m, F (s i) := by
        simp only [hOne,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_one]
      _ = ∑ v ∈ Finset.univ.image s, F v :=
        (Finset.sum_image (s := (Finset.univ : Finset (Fin m))) (f := F) hInj.injOn).symm
      _ ≤ _ := by
        rw [tsum_fintype]
        exact Finset.sum_le_sum_of_subset (Finset.subset_univ (Finset.univ.image s))
  · exact zero_le

end WP.V5.Local.ConformalWitness.ScreenedFiniteCap
