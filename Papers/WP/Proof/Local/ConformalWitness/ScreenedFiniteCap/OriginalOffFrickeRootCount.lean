import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.OriginalOffFrickeRootReadout
import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.NativeRootedCapOmission
import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.SourceFrameCap

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

open Set
open scoped Classical UpperHalfPlane MatrixGroups ENNReal BigOperators
universe u v w

namespace WP.V5.Local.ConformalWitness.ScreenedFiniteCap

open WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.FN
open WP.V5.Local.WPSource WP.V5.Local.BorderedSource WP.V5.Local.WordGraphBorel
open WP.V5.Local.SurfaceRooting WP.V5.Local.FrameRight WP.V5.Local.TupleIntegral
open WP.V5.Local.AreaRootedClasses WP.V5.Local.BasedCarrier
open WP.V5.Local.WindowGroup WP.V5.RawFibre WP.V5.Stage1.TrueCutRecording WP.V5.GenuineChildCut
open WP.V5.Stage1.LiteralCutTransplant WP.V5.Stage1.NativeQuotient
open WP.Geometry.HyperbolicModel.PrimitiveAxisBridge WP.Geometry.HyperbolicCusps
open WP.RandomGeometry WP.V5.Stage1.PositivePlanar

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H}
  (hc : CompleteAmbient A) {SB : SourceBundle A hc} (W : ClassicalWPSource SB)
  (S : ClassicalBorderedSlices W) {g n j : ℕ} (hs : WP.Stable g n) (hg : 2 ≤ g) (L : ℝ)
  {Q : CofiniteSurfaceGroup} {k : ℕ} (R : PeripheralSystem Q.val k)
  {Z : Set (Fin k)} (σ : Set (TotalModuli R Z))

local notation "β" => sourceCuspEquiv W g n hs
local notation "B₀" X => A.model g n X
local notation "Γ₀" X => SB.group g n hs X
local notation "l₀" X => WP.V5.Stage1.CoherentLift.chosenSourceLift (BorderedGeometry.surface (B₀ X))
local instance (X : G.Moduli g n (fun _ => 0)) : DiscreteTopology (l₀ X).group :=
  WP.V5.Stage1.CoherentLift.source_lift_discrete (B₀ X).surface (l₀ X)
local instance (X : G.Moduli g n (fun _ => 0)) : IsCancelSMul (l₀ X).group ℍ :=
  WP.V5.Stage1.CoherentLift.source_lift_free (B₀ X).surface (l₀ X)
local notation "D[" f "]" => generalPlanarStarCut g n 1 (fun _ => j+2) f
local notation "stD[" f "]" => generalPlanarStarCut_stable g n 1 (fun _ => j+2) f hg (fun _ => by omega)
local notation "cap" => Fin.succ (0 : Fin 1)
local notation "test[" f "]" => cutOffIntrinsicFrickeScreen R σ W S D[f] stD[f] cap

/-- Distinct omitted physical cap waists over the same root are counted
with their original labels and Fricke masks, once each. -/
theorem actual_wp_distinct_offFricke_rooted_caps_le
    (F : ∀ (f : PlanarLabelBlocks n 1 (fun _ => j+2)) (p : ActualPoint A hc β D[f] L),
      PieceTuple (G:=G) D[f] (actualLengths A hc β D[f] L p).val)
    (hF : ∀ (f : PlanarLabelBlocks n 1 (fun _ => j+2)) (p : ActualPoint A hc β D[f] L),
      ∃ e : MulticurveCutData.Isomorphism (actualDescriptor A hc β D[f] L p) D[f],
        test[f] (decode A hc β D[f] L W S stD[f] (F f) p) =
          physicalOffIntrinsicFrickeScreen R σ
            (actualPiece A hc β D[f] L p (e.vertexEquiv.symm cap)).model.surface)
    (X : G.Moduli g n (fun _ => 0)) (z : ℍ) {m : ℕ}
    (a : Fin m → NativeAxialPrimitive (Γ₀ X))
    (hz : ∀ i, z ∉ translatedAxis (Γ₀ X) (a i).val)
    (hCap : ∀ i, let p : WaistSideRoot := ⟨((Γ₀ X,(a i).val),z),
        (a i).property.1.1,(a i).property.2,hz i⟩
      hasSimpleWaistTrace (Γ₀ X) (a i).val ∧ pslWaistLength (a i).val ≤ L ∧
      waistOpenSideArea (Γ₀ X) (a i).val z = ENNReal.ofReal (2*Real.pi*((j : ℝ)+1)) ∧
      (hasAtLeastCuspClasses (waistSideGroup p) (j+2) ∧
        ¬hasAtLeastCuspClasses (waistSideGroup p) (j+3)) ∧
      ¬groupInIntrinsicFrickeScreen R Z σ (waistSideGroup p))
    (hDistinct : Function.Injective (fun i => nativeAxialClass (Γ₀ X) (l₀ X) (a i))) :
    (m : ℝ≥0∞) ≤ ∑ f : PlanarLabelBlocks n 1 (fun _ => j+2),
      originalOffFrickeInsideRootSum hc hs L W S D[f] stD[f] R σ cap (F f) j X (projection (Γ₀ X) z) := by
  let A₀ := PlanarLabelBlocks n 1 (fun _ => j+2)
  let B := Window (B₀ X) 1 L
  let U (f : A₀) (ω : B) := Nonempty (MulticurveCutData.Isomorphism
    (descriptor (B₀ X) (hc g n X) (l₀ X) (β X) ω) D[f])
  let ν (f : A₀) (ω : B) : ℝ≥0∞ :=
    if h : U f ω then test[f] (decode A hc β D[f] L W S stD[f] (F f) ⟨X,ω,h⟩) *
      (originalOneWaistInside hc hs L W j X ω).indicator (fun _ => 1) (projection (Γ₀ X) z)
    else 0
  have hit (i : Fin m) : ∃ p : A₀ × B,
      nativeTuple (B₀ X) (hc g n X) (l₀ X) p.2 0 = nativeAxialClass (Γ₀ X) (l₀ X) (a i) ∧
      ν p.1 p.2 = 1 := by
    obtain ⟨hSimple,hLen,hArea,hC,hOff⟩ := hCap i
    obtain ⟨f,ω,hShape,hClass,hRoot,hRead⟩ := actual_wp_rooted_cap_offFricke_readout
      hc W S hs hg L R σ F hF X (a i) z (hz i) hSimple hLen hArea hC
    refine ⟨⟨f,ω⟩,hClass,?_⟩
    have hMask : test[f] (decode A hc β D[f] L W S stD[f] (F f) ⟨X,ω,hShape⟩) = 1 := by
      simpa only [ite_eq_right hOff] using hRead
    have hU : U f ω := hShape
    dsimp only [ν]
    rw [dite_eq_left hU,hMask,indicator_of_mem hRoot,mul_one]
  choose p hp hOne using hit
  have hInj : Function.Injective p := by
    intro i i' h
    apply hDistinct
    calc
      _ = nativeTuple (B₀ X) (hc g n X) (l₀ X) (p i).2 0 := (hp i).symm
      _ = nativeTuple (B₀ X) (hc g n X) (l₀ X) (p i').2 0 :=
        congrArg (fun q : A₀ × B => nativeTuple (B₀ X) (hc g n X) (l₀ X) q.2 0) h
      _ = _ := hp i'
  change (m : ℝ≥0∞) ≤ ∑ f : A₀, ∑' ω : B, ν f ω
  calc
    _ = ∑ i : Fin m, ν (p i).1 (p i).2 := by
      simp only [hOne,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_one]
    _ = ∑ q ∈ Finset.univ.image p, ν q.1 q.2 :=
      (Finset.sum_image (s := (Finset.univ : Finset (Fin m)))
        (f := fun q : A₀ × B => ν q.1 q.2) hInj.injOn).symm
    _ ≤ ∑ q : A₀ × B, ν q.1 q.2 :=
      Finset.sum_le_sum_of_subset (Finset.subset_univ (Finset.univ.image p))
    _ = _ := by
      rw [Fintype.sum_prod_type]
      simp only [tsum_fintype]

/-- The Borel omitted-cap count on the sampled original frame is
bounded by the marked area-root count on the same original surface. -/
theorem actual_wp_frame_offFricke_root_count_le
    (F : ∀ (f : PlanarLabelBlocks n 1 (fun _ => j+2)) (p : ActualPoint A hc β D[f] L),
      PieceTuple (G:=G) D[f] (actualLengths A hc β D[f] L p).val)
    (hF : ∀ (f : PlanarLabelBlocks n 1 (fun _ => j+2)) (p : ActualPoint A hc β D[f] L),
      ∃ e : MulticurveCutData.Isomorphism (actualDescriptor A hc β D[f] L p) D[f],
        test[f] (decode A hc β D[f] L W S stD[f] (F f) p) =
          physicalOffIntrinsicFrickeScreen R σ
            (actualPiece A hc β D[f] L p (e.vertexEquiv.symm cap)).model.surface)
    (X : G.Moduli g n (fun _ => 0)) (d : ℝ) (f : FrameBundle (Γ₀ X)) :
    nativeOpenCapRootCount (fun p => ¬groupInIntrinsicFrickeScreen R Z σ (waistSideGroup p)) j d L
      (readFrameSurface (Γ₀ X) f) ≤ ∑ b : PlanarLabelBlocks n 1 (fun _ => j+2),
        originalOffFrickeInsideRootSum hc hs L W S D[b] stD[b] R σ cap (F b) j X (frameBase (Γ₀ X) f) := by
  obtain ⟨b,rfl⟩ := (Quotient.mk_surjective : Function.Surjective (frameProjection (Γ₀ X))) f
  let Γ := Γ₀ X
  let Δ := reframedSurface Γ b
  let z : ℍ := b • UpperHalfPlane.I
  let E := pslToIsometryHom b
  let hE := reframe_back_deck_conjugacy Γ b
  obtain ⟨lΔ⟩ := WP.V5.Stage1.CoherentLift.nonempty_conjugate_lift Γ.val.group Δ.val.group b⁻¹
    (reframed_group_map Γ b) (l₀ X)
  change nativeOpenCapRootCount (fun p => ¬groupInIntrinsicFrickeScreen R Z σ (waistSideGroup p)) j d L Δ ≤
    ∑ f : PlanarLabelBlocks n 1 (fun _ => j+2),
      originalOffFrickeInsideRootSum hc hs L W S D[f] stD[f] R σ cap (F f) j X (projection Γ z)
  unfold nativeOpenCapRootCount
  apply iSup_le
  intro m
  split_ifs with hm
  · obtain ⟨a,ha,hDistinct⟩ := hm
    choose p hp using ha
    have pPoint (i : Fin m) : (p i).val = ((Δ,a i),UpperHalfPlane.I) := (hp i).1
    have hSrc (i : Fin m) : a i ∈ Δ.val.group ∧ IsAxial (a i) ∧ UpperHalfPlane.I ∉ translatedAxis Δ (a i) := by
      have h := (p i).property
      change (p i).val.1.2 ∈ (p i).val.1.1.val.group ∧ IsAxial (p i).val.1.2 ∧
        (p i).val.2 ∉ translatedAxis (p i).val.1.1 (p i).val.1.2 at h
      rwa [pPoint i] at h
    let p₀ (i : Fin m) : WaistSideRoot := ⟨((Δ,a i),UpperHalfPlane.I),hSrc i⟩
    let q₀ (i : Fin m) := isometricWaistSideRoot (p₀ i) Γ E hE
    let a₀ (i : Fin m) : Deck Δ := ⟨a i,(hSrc i).1⟩
    have hp₀ (i : Fin m) : p i = p₀ i := Subtype.ext (pPoint i)
    have hPrim (i : Fin m) : IsPrimitiveIn Δ.val.group (a i) := by
      have h := (hp i).2.1
      rwa [pPoint i] at h
    let c (i : Fin m) : NativeAxialPrimitive Γ :=
      ⟨(q₀ i).val.1.2,(primitive_isometricDeckEquiv_iff hE (a₀ i)).mpr (hPrim i),(q₀ i).property.2.1⟩
    have hInside (i : Fin m) : z ∉ translatedAxis Γ (c i).val := (q₀ i).property.2.2
    apply actual_wp_distinct_offFricke_rooted_caps_le hc W S hs hg L R σ F hF X z c hInside
    · intro i
      have h : IsPrimitiveIn (p₀ i).val.1.1.val.group (p₀ i).val.1.2 ∧ _ := hp₀ i ▸ (hp i).2
      obtain ⟨_,hSimple,_,hLen,hC,hArea,hOff⟩ := h
      obtain ⟨_,_,hArea',hC',_⟩ := actual_cap_side_geometry_isometric (p₀ i) Γ E hE lΔ (l₀ X)
      have hMask := groupInIntrinsicFrickeScreen_isometric_iff R Z σ _ _ _
        (waistSideGroup_isometricWaistSideRoot (p₀ i) Γ E hE)
      exact ⟨(simple_isometricDeckEquiv_iff hE (a₀ i) (hSrc i).2.1).mpr hSimple,
        (pslWaistLength_isometricDeckEquiv hE (a₀ i) (hSrc i).2.1).trans_le hLen.2,
        hArea'.trans hArea,⟨(hC' _).mpr hC.1,fun h => hC.2 ((hC' _).mp h)⟩,
        fun h => hOff (hMask.mpr h)⟩
    · intro i i' h
      by_contra hne
      apply hDistinct hne
      apply (cuspConjugate_isometricDeckEquiv_iff hE (a₀ i) (a₀ i')).mp
      exact (nativeAxialClass_eq_iff Γ (l₀ X) (c i) (c i')).mp h
  · exact zero_le

end WP.V5.Local.ConformalWitness.ScreenedFiniteCap
