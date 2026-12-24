import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.OriginalNativeNearCapOmission
import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.OriginalPlanarCapFibres
import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.SourceFrameCap
import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.SourceFrameWaist
import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.OriginalWaistCountFibreArea

/-! Literal nearby waists of all large finite planar cap types, with the
same actual original finite candidate catalogue. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

open Set MeasureTheory Metric
open scoped Classical UpperHalfPlane MatrixGroups ENNReal BigOperators
universe v w

namespace WP.V5.Local.ConformalWitness.ScreenedFiniteCap

open WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.BorderedSource
open WP.V5.Local.FN WP.V5.Local.WPSource WP.V5.Local.BasedCarrier WP.V5.Local.WordGraphBorel
open WP.V5.Local.SurfaceRooting WP.V5.Local.FrameRight WP.V5.Local.WindowGroup WP.V5.Local.TupleIntegral
open WP.V5.Local.AreaRootedClasses WP.V5.RawFibre
open WP.V5.Local.ConformalWitness.ShortNetwork WP.V5.Local.ConformalWitness.Neighborhoods
open WP.V5.Stage1.TrueCutRecording WP.V5.Stage1.NativeQuotient WP.V5.Stage1.LiteralCutTransplant
open WP.V5.Local.ConformalWitness.RootedGeodesics
open WP.Geometry.HyperbolicModel.PrimitiveAxisBridge

def nativeNearbyLargeCapWaist (K : ℕ) (d L r : ℝ) (Γ : SurfaceGroup) (a : PSL2) : Prop :=
  ∃ j : ℕ, K ≤ j ∧ nativeNearbyCapWaist (fun _ => True) j d L r Γ a

theorem measurableSet_nativeNearbyLargeCapWaist (K : ℕ) (d L r : ℝ) :
    MeasurableSet {p : SurfaceGroup × PSL2 | nativeNearbyLargeCapWaist K d L r p.1 p.2} := by
  have hSet : {p : SurfaceGroup × PSL2 | nativeNearbyLargeCapWaist K d L r p.1 p.2} =
      ⋃ j : {j : ℕ // K ≤ j}, {p | nativeNearbyCapWaist (fun _ => True) j.val d L r p.1 p.2} := by
    ext p
    exact ⟨fun ⟨j,hj,h⟩ => mem_iUnion.mpr ⟨⟨j,hj⟩,h⟩,
      fun h => by obtain ⟨j,hj⟩ := mem_iUnion.mp h; exact ⟨j.val,j.property,hj⟩⟩
  rw [hSet]
  exact MeasurableSet.iUnion fun j =>
    measurableSet_nativeNearbyCapWaist _ (by simpa only [Set.ofPred_true] using MeasurableSet.univ) j.val d L r

/-- Each unoriented actual waist is counted once, across all large cap
sizes whose true finite planar side meets the given type threshold. -/
def nativeNearbyLargeCapCount (K : ℕ) (d L r : ℝ) (Γ : SurfaceGroup) : ℝ≥0∞ :=
  ⨆ m : ℕ, if ∃ a : Fin m → PSL2, (∀ i, nativeNearbyLargeCapWaist K d L r Γ (a i)) ∧
    Pairwise fun i j => ¬cuspConjugate Γ (a i) (a j) then (m : ℝ≥0∞) else 0

theorem measurable_nativeNearbyLargeCapCount (K : ℕ) (d L r : ℝ) :
    Measurable (nativeNearbyLargeCapCount K d L r) := by
  unfold nativeNearbyLargeCapCount
  apply Measurable.iSup
  intro m
  apply Measurable.ite _ measurable_const measurable_const
  apply measurableSet_pairwise_waist_witnesses _ (measurableSet_nativeNearbyLargeCapWaist K d L r)
  rintro Γ a ⟨_,_,h⟩
  exact h.1.1.1

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{0,v} P}
  {H : HyperbolicCurveGeometry.{0,v,w} G} (A : AmbientRealization H) (hc : CompleteAmbient A)
  {SB : SourceBundle A hc} (W₀ : ClassicalWPSource SB) {g n : ℕ} (hs : WP.Stable g n)

local notation "B₀" X => A.model g n X
local notation "Γ₀" X => SB.group g n hs X
local notation "l₀" X => WP.V5.Stage1.CoherentLift.chosenSourceLift (BorderedGeometry.surface (B₀ X))
local instance nearbyLargeCap_sourceDiscrete (X : G.Moduli g n (fun _ => 0)) : DiscreteTopology (l₀ X).group :=
  WP.V5.Stage1.CoherentLift.source_lift_discrete (B₀ X).surface (l₀ X)
local instance nearbyLargeCap_sourceFree (X : G.Moduli g n (fun _ => 0)) : IsCancelSMul (l₀ X).group ℍ :=
  WP.V5.Stage1.CoherentLift.source_lift_free (B₀ X).surface (l₀ X)

/-- A large side on the area-rooted original frame reads the true
nonoriented candidate and the true nearby root tube of its original
unrooted surface. The original deck conjugation is kept in the output. -/
theorem actual_frame_large_cap_in_original_candidate
    (X : G.Moduli g n (fun _ => 0)) (b : PSL2) (K : ℕ) (d L r : ℝ) (a : PSL2)
    (h : nativeNearbyLargeCapWaist K d L r (readFrameSurface (Γ₀ X) (frameProjection (Γ₀ X) b)) a) :
    let Γ := Γ₀ X
    let f := frameProjection Γ b
    let Δ := reframedSurface Γ b
    let hE := reframe_back_deck_conjugacy Γ b
    let := nativeMetric Γ
    ∃ (a₀ : Deck Δ) (c : NativeAxialPrimitive Γ),
      a₀.val = a ∧ c.val = (isometricDeckEquiv Δ Γ (pslToIsometryHom b) hE a₀ : PSL2) ∧
      nativeAxialClass Γ (l₀ X) c ∈ originalX1CandidateWaists A hc W₀ hs X K L ∧
      infDist (frameBase Γ f) (nativeLiftIsometry Γ (l₀ X) ''
        Classes.trace (l₀ X).group (nativeAxialClass Γ (l₀ X) c)) ≤ r := by
  let Γ := Γ₀ X
  let Δ := reframedSurface Γ b
  let E := pslToIsometryHom b
  let hE := reframe_back_deck_conjugacy Γ b
  let := nativeMetric Γ
  obtain ⟨j,hj,hNear,x,p,hRoot,hPrim,hSimple,hSep,hLen,hC,hArea,_⟩ := h
  have hSrc : a ∈ Δ.val.group ∧ IsAxial a ∧ x ∉ translatedAxis Δ a := by
    have hP := p.property
    change p.val.1.2 ∈ p.val.1.1.val.group ∧ IsAxial p.val.1.2 ∧ p.val.2 ∉ translatedAxis p.val.1.1 p.val.1.2 at hP
    rwa [hRoot] at hP
  let p₀ : WaistSideRoot := ⟨((Δ,a),x),hSrc⟩
  have hEq : p = p₀ := Subtype.ext hRoot
  have hPrim₀ : IsPrimitiveIn p₀.val.1.1.val.group p₀.val.1.2 := hEq ▸ hPrim
  have hSimple₀ : hasSimpleWaistTrace p₀.val.1.1 p₀.val.1.2 := hEq ▸ hSimple
  have hLen₀ : pslWaistLength p₀.val.1.2 ∈ Icc d L := hEq ▸ hLen
  have hArea₀ : waistOpenSideArea p₀.val.1.1 p₀.val.1.2 p₀.val.2 =
      ENNReal.ofReal (2 * Real.pi * ((j : ℝ)+1)) := hEq ▸ hArea
  let q := isometricWaistSideRoot p₀ Γ E hE
  let a₀ : Deck Δ := ⟨a,hSrc.1⟩
  let c : NativeAxialPrimitive Γ := ⟨q.val.1.2,
    (primitive_isometricDeckEquiv_iff hE a₀).mpr hPrim₀,q.property.2.1⟩
  obtain ⟨lΔ⟩ := WP.V5.Stage1.CoherentLift.nonempty_conjugate_lift Γ.val.group Δ.val.group b⁻¹
    (reframed_group_map Γ b) (l₀ X)
  obtain ⟨_,_,hArea',hC',_⟩ := actual_cap_side_geometry_isometric p₀ Γ E hE lΔ (l₀ X)
  have hS : hasSimpleWaistTrace Γ c.val := (simple_isometricDeckEquiv_iff hE a₀ hSrc.2.1).mpr hSimple₀
  have hL : pslWaistLength c.val ≤ L :=
    (pslWaistLength_isometricDeckEquiv hE a₀ hSrc.2.1).trans_le hLen₀.2
  have hC₀ : hasAtLeastCuspClasses (waistSideGroup p₀) (j+2) ∧
      ¬hasAtLeastCuspClasses (waistSideGroup p₀) (j+3) := hEq ▸ hC
  obtain ⟨ω,hω,_⟩ := original_wp_cap_mem_planar_fibre A hc W₀ hs X c (E x) q.property.2.2 hS
    j L hL (hArea'.trans hArea₀) ⟨(hC' _).mpr hC₀.1,fun h => hC₀.2 ((hC' _).mp h)⟩
  obtain ⟨labels,hPlan,hCard⟩ := ω.property
  have hjn : j+2 ≤ n := by simpa only [hCard,Fintype.card_fin] using Finset.card_le_univ labels
  have hIndex : j-K ∈ Finset.range (n-K-1) := Finset.mem_range.mpr (by omega)
  have hK : planarClass (j-K+K+2) (descriptor (B₀ X) (hc g n X) (l₀ X) (sourceCuspEquiv W₀ g n hs X) ω.val) :=
    ⟨labels,hPlan,by omega⟩
  let u := nativeAxialClass Γ (l₀ X) c
  have hMember : u ∈ originalX1CandidateWaists A hc W₀ hs X K L := by
    apply (mem_originalX1CandidateWaists A hc W₀ hs X K L u).mpr
    exact ⟨ω.val,Or.inr (Or.inr ⟨j-K,hIndex,hK⟩),hω⟩
  obtain ⟨y,hyR,hyA⟩ := hNear.2.2.2.2
  have hY : E y ∈ axisSet c.val := by
    rw [show axisSet c.val = E '' axisSet a from axisSet_isometricDeckEquiv hE a₀ hSrc.2.1]
    exact mem_image_of_mem E hyA
  have hTrace : projection Γ (E y) ∈ nativeLiftIsometry Γ (l₀ X) '' Classes.trace (l₀ X).group u := by
    refine ⟨WP.Geometry.HyperbolicModel.OrbitSurface.projection (l₀ X).group (E y),?_,nativeLift_projection Γ (l₀ X) _⟩
    rw [show u = nativeAxialClass Γ (l₀ X) c from rfl,nativeAxialClass_trace Γ (l₀ X) c]
    exact mem_image_of_mem _ hY
  have hTube : infDist (frameBase Γ (frameProjection Γ b))
      (nativeLiftIsometry Γ (l₀ X) '' Classes.trace (l₀ X).group u) ≤ r := by
    apply (infDist_le_dist_of_mem hTrace).trans
    change dist (projection Γ (E UpperHalfPlane.I)) (projection Γ (E y)) ≤ r
    rw [←nativeLift_projection Γ (l₀ X) (E UpperHalfPlane.I),←nativeLift_projection Γ (l₀ X) (E y),
      (nativeLiftIsometry Γ (l₀ X)).dist_eq]
    exact (WP.Geometry.HyperbolicModel.OrbitSurface.dist_projection_le (l₀ X).group _ _).trans
      (by rwa [E.dist_eq,dist_comm])
  exact ⟨a₀,c,rfl,rfl,hMember,hTube⟩

/-- All distinct large-cap waist incidences are charged within the actual
candidate tubes, retaining every member of the finite rooted family. -/
theorem actual_frame_large_cap_count_le_candidate_sum
    (X : G.Moduli g n (fun _ => 0)) (f : FrameBundle (Γ₀ X)) (K : ℕ) (d L r : ℝ) :
    nativeNearbyLargeCapCount K d L r (readFrameSurface (Γ₀ X) f) ≤
      ∑ c ∈ originalX1CandidateWaists A hc W₀ hs X K L,
        (originalClosedWaistFibre (Γ₀ X) (l₀ X) r c).indicator
          (fun _ => (1 : ℝ≥0∞)) (frameBase (Γ₀ X) f) := by
  obtain ⟨b,rfl⟩ := (Quotient.mk_surjective : Function.Surjective (frameProjection (Γ₀ X))) f
  let Γ := Γ₀ X
  let Δ := reframedSurface Γ b
  let E := pslToIsometryHom b
  let hE := reframe_back_deck_conjugacy Γ b
  let T := originalX1CandidateWaists A hc W₀ hs X K L
  let V (c : Classes.Primitive (l₀ X).group) :=
    (originalClosedWaistFibre Γ (l₀ X) r c).indicator
      (fun _ => (1 : ℝ≥0∞)) (frameBase Γ (frameProjection Γ b))
  change nativeNearbyLargeCapCount K d L r Δ ≤ ∑ c ∈ T, V c
  unfold nativeNearbyLargeCapCount
  apply iSup_le
  intro m
  split_ifs with hm
  · obtain ⟨a,ha,hDistinct⟩ := hm
    have hEach (i : Fin m) := actual_frame_large_cap_in_original_candidate A hc W₀ hs X b K d L r (a i) (ha i)
    choose g c hg hc₀ hT hTube using hEach
    let q (i : Fin m) := nativeAxialClass Γ (l₀ X) (c i)
    have hInj : Function.Injective q := by
      intro i j hq
      by_contra hij
      apply hDistinct hij
      have hEq := (nativeAxialClass_eq_iff Γ (l₀ X) (c i) (c j)).mp hq
      rw [hc₀ i,hc₀ j] at hEq
      have hOrig := (cuspConjugate_isometricDeckEquiv_iff hE (g i) (g j)).mp hEq
      rwa [hg i,hg j] at hOrig
    have hV (i : Fin m) : V (q i) = 1 := by
      apply indicator_of_mem
      exact hTube i
    calc
      _ = ∑ i : Fin m, V (q i) := by
        simp only [hV,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_one]
      _ = ∑ c ∈ Finset.univ.image q, V c :=
        (Finset.sum_image (s := (Finset.univ : Finset (Fin m))) (f := V) hInj.injOn).symm
      _ ≤ ∑ c ∈ T, V c := Finset.sum_le_sum_of_subset fun c hc => by
        obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hc
        exact hT i
  · exact zero_le

end WP.V5.Local.ConformalWitness.ScreenedFiniteCap
