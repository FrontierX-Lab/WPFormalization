import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.OriginalOffFrickeRootReadout
import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.OriginalNativeNearCapOmission
import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.SourceFrameCap

/-! Exact original near-waist root support for the X.1 compact remainder. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

open Set Metric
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
open WP.V5.Local.ConformalWitness.CuspDiskFamily
open WP.V5.Local.ConformalWitness.ShortNetwork WP.V5.Local.ConformalWitness.Neighborhoods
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

private theorem mem_originalWaistTube_of_actual_axis (X : G.Moduli g n (fun _ => 0))
    (a : NativeAxialPrimitive (Γ₀ X)) (x y : ℍ) (hy : y ∈ axisSet a.val)
    {r : ℝ} (hDist : dist x y ≤ r) (ω : Window (B₀ X) 1 L)
    (hClass : nativeTuple (B₀ X) (hc g n X) (l₀ X) ω 0 = nativeAxialClass (Γ₀ X) (l₀ X) a) :
    projection (Γ₀ X) x ∈ originalOneWaistTube hc (SB:=SB) hs L r X ω := by
  let Γ := Γ₀ X
  let l := l₀ X
  let := nativeMetric Γ
  let c := nativeTuple (B₀ X) (hc g n X) l ω 0
  have hyTrace : projection Γ y ∈ nativeLiftIsometry Γ l '' Classes.trace l.group c := by
    refine ⟨WP.Geometry.HyperbolicModel.OrbitSurface.projection l.group y,?_,nativeLift_projection Γ l y⟩
    rw [show c = nativeAxialClass Γ l a from hClass,nativeAxialClass_trace Γ l a]
    exact mem_image_of_mem _ hy
  change infDist (projection Γ x) (nativeLiftIsometry Γ l '' Classes.trace l.group c) ≤ r
  apply (infDist_le_dist_of_mem hyTrace).trans
  rw [←nativeLift_projection Γ l x,←nativeLift_projection Γ l y,(nativeLiftIsometry Γ l).dist_eq]
  exact (WP.Geometry.HyperbolicModel.OrbitSurface.dist_projection_le l.group x y).trans hDist

/-- Distinct true nearby original waist classes produce distinct labelled
near-root terms with identical omitted Fricke mark. Their cap probes
may lie outside the observed neighborhood or away from the area root. -/
theorem actual_wp_frame_offFricke_near_count_le
    (F : ∀ (f : PlanarLabelBlocks n 1 (fun _ => j+2)) (p : ActualPoint A hc β D[f] L),
      PieceTuple (G:=G) D[f] (actualLengths A hc β D[f] L p).val)
    (hF : ∀ (f : PlanarLabelBlocks n 1 (fun _ => j+2)) (p : ActualPoint A hc β D[f] L),
      ∃ e : MulticurveCutData.Isomorphism (actualDescriptor A hc β D[f] L p) D[f],
        test[f] (decode A hc β D[f] L W S stD[f] (F f) p) =
          physicalOffIntrinsicFrickeScreen R σ
            (actualPiece A hc β D[f] L p (e.vertexEquiv.symm cap)).model.surface)
    (X : G.Moduli g n (fun _ => 0)) (d r : ℝ) (f : FrameBundle (Γ₀ X)) :
    nativeNearbyOffFrickeCapCount R Z σ j d L r (readFrameSurface (Γ₀ X) f) ≤
      ∑ b : PlanarLabelBlocks n 1 (fun _ => j+2),
        originalOffFrickeNearRootSum hc hs L r W S D[b] stD[b] R σ cap (F b) X (frameBase (Γ₀ X) f) := by
  obtain ⟨b,rfl⟩ := (Quotient.mk_surjective : Function.Surjective (frameProjection (Γ₀ X))) f
  let Γ := Γ₀ X
  let Δ := reframedSurface Γ b
  let z : ℍ := b • UpperHalfPlane.I
  let E := pslToIsometryHom b
  let hE := reframe_back_deck_conjugacy Γ b
  obtain ⟨lΔ⟩ := WP.V5.Stage1.CoherentLift.nonempty_conjugate_lift Γ.val.group Δ.val.group b⁻¹
    (reframed_group_map Γ b) (l₀ X)
  let V := PlanarLabelBlocks n 1 (fun _ => j+2)
  let B := Window (B₀ X) 1 L
  let U (f : V) (ω : B) := Nonempty (MulticurveCutData.Isomorphism
    (descriptor (B₀ X) (hc g n X) (l₀ X) (β X) ω) D[f])
  let ν (f : V) (ω : B) : ℝ≥0∞ :=
    if h : U f ω then test[f] (decode A hc β D[f] L W S stD[f] (F f) ⟨X,ω,h⟩) *
      (originalOneWaistTube hc (SB:=SB) hs L r X ω).indicator (fun _ => 1) (projection Γ z)
    else 0
  change nativeNearbyOffFrickeCapCount R Z σ j d L r Δ ≤ ∑ f : V, ∑' ω : B, ν f ω
  unfold nativeNearbyOffFrickeCapCount nativeNearbyCapCount
  apply iSup_le
  intro m
  split_ifs with hm
  · obtain ⟨a,ha,hDistinct⟩ := hm
    have hProbe (i : Fin m) := (ha i).2
    choose x p hp using hProbe
    have pPoint (i : Fin m) : (p i).val = ((Δ,a i),x i) := (hp i).1
    have hSrc (i : Fin m) : a i ∈ Δ.val.group ∧ IsAxial (a i) ∧ x i ∉ translatedAxis Δ (a i) := by
      have h := (p i).property
      change (p i).val.1.2 ∈ (p i).val.1.1.val.group ∧ IsAxial (p i).val.1.2 ∧
        (p i).val.2 ∉ translatedAxis (p i).val.1.1 (p i).val.1.2 at h
      rwa [pPoint i] at h
    let p₀ (i : Fin m) : WaistSideRoot := ⟨((Δ,a i),x i),hSrc i⟩
    let q (i : Fin m) := isometricWaistSideRoot (p₀ i) Γ E hE
    let a₀ (i : Fin m) : Deck Δ := ⟨a i,(hSrc i).1⟩
    have hp₀ (i : Fin m) : p i = p₀ i := Subtype.ext (pPoint i)
    have hPrim (i : Fin m) : IsPrimitiveIn Δ.val.group (a i) := (ha i).1.1
    let c (i : Fin m) : NativeAxialPrimitive Γ :=
      ⟨(q i).val.1.2,(primitive_isometricDeckEquiv_iff hE (a₀ i)).mpr (hPrim i),(q i).property.2.1⟩
    have hEntry (i : Fin m) : ∃ q' : V × B,
        nativeTuple (B₀ X) (hc g n X) (l₀ X) q'.2 0 = nativeAxialClass Γ (l₀ X) (c i) ∧
        ν q'.1 q'.2 = 1 := by
      have h : IsPrimitiveIn (p₀ i).val.1.1.val.group (p₀ i).val.1.2 ∧ _ := hp₀ i ▸ (hp i).2
      obtain ⟨_,hS,_,hLen,hC,hArea,hOff⟩ := h
      obtain ⟨_,_,hArea',hC',_⟩ := actual_cap_side_geometry_isometric (p₀ i) Γ E hE lΔ (l₀ X)
      have hs' : hasSimpleWaistTrace Γ (c i).val := (simple_isometricDeckEquiv_iff hE (a₀ i) (hSrc i).2.1).mpr hS
      have hLen' : pslWaistLength (c i).val ≤ L :=
        (pslWaistLength_isometricDeckEquiv hE (a₀ i) (hSrc i).2.1).trans_le hLen.2
      have hMask := groupInIntrinsicFrickeScreen_isometric_iff R Z σ _ _ _
        (waistSideGroup_isometricWaistSideRoot (p₀ i) Γ E hE)
      obtain ⟨f,ω,hShape,hClass,_,hRead⟩ := actual_wp_rooted_cap_offFricke_readout
        hc W S hs hg L R σ F hF X (c i) (E (x i)) (q i).property.2.2 hs' hLen'
        (hArea'.trans hArea) ⟨(hC' _).mpr hC.1,fun h => hC.2 ((hC' _).mp h)⟩
      obtain ⟨y,hyR,hyAxis⟩ := (ha i).1.2.2.2.2
      have hAxis' : E y ∈ axisSet (c i).val := by
        rw [show axisSet (c i).val = E '' axisSet (a i) from axisSet_isometricDeckEquiv hE (a₀ i) (hSrc i).2.1]
        exact mem_image_of_mem _ hyAxis
      have hClose : dist z (E y) ≤ r := by
        change dist (E UpperHalfPlane.I) (E y) ≤ r
        rw [E.dist_eq,dist_comm]
        exact hyR
      have hTube := mem_originalWaistTube_of_actual_axis hc hs L X (c i) z (E y) hAxis' hClose ω hClass
      have hOff' : ¬groupInIntrinsicFrickeScreen R Z σ (waistSideGroup (q i)) := fun hm => hOff (hMask.mpr hm)
      have hVal : test[f] (decode A hc β D[f] L W S stD[f] (F f) ⟨X,ω,hShape⟩) = 1 := by
        exact hRead.trans (ite_eq_right hOff')
      refine ⟨⟨f,ω⟩,hClass,?_⟩
      have hU : U f ω := hShape
      dsimp only [ν]
      rw [dite_eq_left hU,hVal,indicator_of_mem hTube,mul_one]
    choose x' hClass hOne using hEntry
    have hInj : Function.Injective x' := by
      intro i i' hh
      by_contra hneq
      apply hDistinct hneq
      apply (cuspConjugate_isometricDeckEquiv_iff hE (a₀ i) (a₀ i')).mp
      apply (nativeAxialClass_eq_iff Γ (l₀ X) (c i) (c i')).mp
      exact (hClass i).symm.trans (hh.symm ▸ hClass i')
    calc
      _ = ∑ i : Fin m, ν (x' i).1 (x' i).2 := by
        simp only [hOne,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_one]
      _ = ∑ q' ∈ Finset.univ.image x', ν q'.1 q'.2 :=
        (Finset.sum_image (s := (Finset.univ : Finset (Fin m))) (f := fun q' : V × B => ν q'.1 q'.2)
          hInj.injOn).symm
      _ ≤ ∑ q' : V × B, ν q'.1 q'.2 :=
        Finset.sum_le_sum_of_subset (Finset.subset_univ (Finset.univ.image x'))
      _ = _ := by rw [Fintype.sum_prod_type]; simp only [tsum_fintype]
  · exact zero_le

end WP.V5.Local.ConformalWitness.ScreenedFiniteCap
