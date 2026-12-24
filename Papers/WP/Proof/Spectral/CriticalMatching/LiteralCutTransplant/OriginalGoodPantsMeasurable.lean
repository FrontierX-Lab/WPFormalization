import Papers.WP.Proof.Spectral.CriticalMatching.LiteralCutTransplant.OriginalGoodPantsSideMatch

/-! Exact original WP moving counts. The native Borel test is transported
back to the original two-cusp catalog before counting any class. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal Classical
universe u v w z

namespace WP.V5.Stage1.LiteralCutTransplant

open WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortActualCutRealizationGeometry
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.BasedCarrier
open WP.V5.Local.ConformalWitness.ScreenedFiniteCap WP.V5.Local.WordGraphBorel
open WP.V5.PreassignedCut WP.V5.Stage1.CoherentLift WP.V5.Stage1.CutNeighborhood
open WP.Geometry.HyperbolicModel.PrimitiveAxisBridge WP.Geometry.HyperbolicModel.FiniteCut

private abbrev wpWaistRoot {Γ : SurfaceGroup} (a : NativeAxialPrimitive Γ) (z : ℍ)
    (hz : z ∉ translatedAxis Γ a.val) : WaistSideRoot :=
  ⟨((Γ,a.val),z),a.property.1.1,a.property.2,hz⟩

private theorem root_at_original {Γ : SurfaceGroup} (a : NativeAxialPrimitive Γ)
    (p : WaistSideRoot) (hp : p.val.1 = (Γ,a.val)) :
    ∃ (z : ℍ) (hz : z ∉ translatedAxis Γ a.val), p = wpWaistRoot a z hz := by
  have hAxis : translatedAxis p.val.1.1 p.val.1.2 = translatedAxis Γ a.val :=
    congrArg (fun b : SurfaceGroup × PSL2 => translatedAxis b.1 b.2) hp
  have hz : p.val.2 ∉ translatedAxis Γ a.val := hAxis ▸ p.property.2.2
  exact ⟨p.val.2,hz,Subtype.ext (Prod.ext hp rfl)⟩

section Geometry

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H}
  {T : MulticurveTopology.{u,v,w,z} G H}
  (AC : AmbientCurveCompatibility A T) (Cuts : ActualCutRealizationData A T AC.complete_domain)
  {g n : ℕ} (hs : WP.Stable g n) (hg : 1 ≤ g)
  (X : G.Moduli g n (fun _ => 0)) (W : SourceBundle A AC.complete_domain)
  (l : SL2Lift (sourceDeck (A.model g n X).surface)) (S : ℝ)

local notation "B" => A.model g n X
local notation "hc" => AC.complete_domain g n X
local notation "Γ" => W.group g n hs X
local notation "Candidate" => {γ : H.Primitive g n X // γ ∈ H.shortPlanar X 2 S}
local instance : DiscreteTopology l.group := source_lift_discrete (B).surface l
local instance : IsCancelSMul l.group ℍ := source_lift_free (B).surface l
local notation "readCurve" => originalCurveOfNative AC hs X W l

private theorem originalMovingPantsCut_eq_decoded (a : NativeAxialPrimitive Γ)
    (hγ : readCurve a ∈ H.shortPlanar X 2 S) :
    originalMovingPantsCut AC X S l ⟨readCurve a,hγ⟩ = {nativeAxialClass Γ l a} := by
  unfold originalMovingPantsCut
  rw [originalCurveOfNative_cut_class AC hs X W l a]

private theorem originalMovingPantsCut_open_iff (a : NativeAxialPrimitive Γ)
    (hγ : readCurve a ∈ H.shortPlanar X 2 S) (z : ℍ) :
    z ∈ cutOpen l.group (originalMovingPantsCut AC X S l ⟨readCurve a,hγ⟩) ↔
      z ∉ translatedAxis Γ a.val := by
  rw [originalMovingPantsCut_eq_decoded AC hs X W l S a hγ,nativeAxialClass_cutOpen Γ l a]
  rfl

private theorem wpSide_eq_cut (a : NativeAxialPrimitive Γ) (z : ℍ)
    (hz : z ∉ translatedAxis Γ a.val) :
    waistLiftSide (wpWaistRoot a z hz) = cutComponent l.group {nativeAxialClass Γ l a} z :=
  (rootedOriginalCut_component (wpWaistRoot a z hz) l a.property.1).symm

private theorem wpTube_iff_not_inj (a : NativeAxialPrimitive Γ) (z : ℍ)
    (hz : z ∉ translatedAxis Γ a.val) (hγ : readCurve a ∈ H.shortPlanar X 2 S) (R : ℝ) :
    let F := originalMovingPantsCut AC X S l ⟨readCurve a,hγ⟩
    nativeWaistTubeCollision (wpWaistRoot a z hz) R ↔
      ¬ InjOn (ambientMap l.group F z) (coreNeighborhood l.group F z R) := by
  dsimp only
  rw [originalMovingPantsCut_eq_decoded AC hs X W l S a hγ]
  let c := nativeAxialClass Γ l a
  let hZ := rootedOriginalCut_mem_open (wpWaistRoot a z hz) l a.property.1
  let p := nativeWaistSideOfCut Γ l c z hZ
  have hC : waistLiftSide (wpWaistRoot a z hz) = waistLiftSide p :=
    (wpSide_eq_cut AC hs X W l a z hz).trans (nativeWaistSideOfCut_lift_eq Γ l c z hZ).symm
  exact (nativeWaistTubeCollision_congr (wpWaistRoot a z hz) p rfl hC R).trans
    (nativeWaistTubeCollision_iff_original Γ l c z hZ R)

private theorem originalMovingPants_image_closure (a : NativeAxialPrimitive Γ)
    (hγ : readCurve a ∈ H.shortPlanar X 2 S) (z : ℍ)
    (hY : sourceImage B hc l (originalMovingPantsCut AC X S l ⟨readCurve a,hγ⟩) z =
      (originalMovingPantsPiece AC Cuts hg X S ⟨readCurve a,hγ⟩).point ''
        intrinsicInterior (originalMovingPantsPiece AC Cuts hg X S ⟨readCurve a,hγ⟩).model) :
    closure (CoherentLift.sourceIsometry (B).surface hc l ''
      ambientComponentImage l.group {nativeAxialClass Γ l a} z) =
        range (originalMovingPantsPiece AC Cuts hg X S ⟨readCurve a,hγ⟩).point := by
  rw [originalMovingPantsCut_eq_decoded AC hs X W l S a hγ] at hY
  change closure (sourceImage B hc l {nativeAxialClass Γ l a} z) = _
  rw [hY]
  unfold originalMovingPantsPiece
  exact (intrinsic_point_range_eq_closure_interior _ (Cuts.region _ _ _ _ _)).symm

private theorem wpGap_eq_original (a b : NativeAxialPrimitive Γ) (x y : ℍ)
    (hx : x ∉ translatedAxis Γ a.val) (hy : y ∉ translatedAxis Γ b.val)
    (hγ : readCurve a ∈ H.shortPlanar X 2 S) (hβ : readCurve b ∈ H.shortPlanar X 2 S)
    (hX : sourceImage B hc l (originalMovingPantsCut AC X S l ⟨readCurve a,hγ⟩) x =
      (originalMovingPantsPiece AC Cuts hg X S ⟨readCurve a,hγ⟩).point ''
        intrinsicInterior (originalMovingPantsPiece AC Cuts hg X S ⟨readCurve a,hγ⟩).model)
    (hY : sourceImage B hc l (originalMovingPantsCut AC X S l ⟨readCurve b,hβ⟩) y =
      (originalMovingPantsPiece AC Cuts hg X S ⟨readCurve b,hβ⟩).point ''
        intrinsicInterior (originalMovingPantsPiece AC Cuts hg X S ⟨readCurve b,hβ⟩).model) :
    nativeWaistGap (wpWaistRoot a x hx) (wpWaistRoot b y hy) =
      originalMovingPantsGap AC Cuts hg X S ⟨readCurve a,hγ⟩ ⟨readCurve b,hβ⟩ := by
  let c := nativeAxialClass Γ l a
  let d := nativeAxialClass Γ l b
  let h₀ := rootedOriginalCut_mem_open (wpWaistRoot a x hx) l a.property.1
  let h₁ := rootedOriginalCut_mem_open (wpWaistRoot b y hy) l b.property.1
  let p := nativeWaistSideOfCut Γ l c x h₀
  let q := nativeWaistSideOfCut Γ l d y h₁
  have hp : waistLiftSide (wpWaistRoot a x hx) = waistLiftSide p :=
    (wpSide_eq_cut AC hs X W l a x hx).trans (nativeWaistSideOfCut_lift_eq Γ l c x h₀).symm
  have hq : waistLiftSide (wpWaistRoot b y hy) = waistLiftSide q :=
    (wpSide_eq_cut AC hs X W l b y hy).trans (nativeWaistSideOfCut_lift_eq Γ l d y h₁).symm
  rw [nativeWaistGap_congr_left (wpWaistRoot a x hx) p (wpWaistRoot b y hy) rfl hp,
    nativeWaistGap_congr_right p (wpWaistRoot b y hy) q hq]
  have he := nativeWaistGap_eq_original Γ l (CoherentLift.sourceIsometry (B).surface hc l)
    c d x y h₀ h₁
  dsimp only at he
  rw [originalMovingPants_image_closure AC Cuts hs hg X W l S a hγ x hX,
    originalMovingPants_image_closure AC Cuts hs hg X W l S b hβ y hY] at he
  exact he

private theorem nativeTooClose_iff_original (a : NativeAxialPrimitive Γ) (x : ℍ)
    (hx : x ∉ translatedAxis Γ a.val) (hγ : readCurve a ∈ H.shortPlanar X 2 S)
    (hX : sourceImage B hc l (originalMovingPantsCut AC X S l ⟨readCurve a,hγ⟩) x =
      (originalMovingPantsPiece AC Cuts hg X S ⟨readCurve a,hγ⟩).point ''
        intrinsicInterior (originalMovingPantsPiece AC Cuts hg X S ⟨readCurve a,hγ⟩).model)
    (R : ℝ) :
    nativeTooClose S R (wpWaistRoot a x hx) ↔ ∃ β : Candidate, readCurve a ≠ β.val ∧
      originalMovingPantsGap AC Cuts hg X S ⟨readCurve a,hγ⟩ β ≤ 2 * R := by
  constructor
  · rintro ⟨b,_,hB,hNe,q,hq,hQ,hNear⟩
    let b' : NativeAxialPrimitive Γ := ⟨b,hB.1,hB.2.1⟩
    obtain ⟨y,hy,rfl⟩ := root_at_original b' q hq
    obtain ⟨hβ,hY⟩ := (nativeTwoCuspPantsRoot_iff_original_side AC Cuts hs hg X W l b'
      y hy hB.2.2.1 S hB.2.2.2).mp hQ
    refine ⟨⟨readCurve b',hβ⟩,fun h => hNe ((originalCurveOfNative_eq_iff AC hs X W l a b').mp h),?_⟩
    exact (wpGap_eq_original AC Cuts hs hg X W l S a b' x y hx hy hγ hβ hX hY) ▸ hNear
  · rintro ⟨β,hNe,hNear⟩
    obtain ⟨b,hb⟩ := originalCurveOfNative_surjective AC hs X W l β.val
    have hβ : readCurve b ∈ H.shortPlanar X 2 S := hb.symm ▸ β.property
    have hSame : (⟨readCurve b,hβ⟩ : Candidate) = β := Subtype.ext hb
    obtain ⟨hL,U,hU,_⟩ := (H.mem_shortPlanar X 2 S (readCurve b)).mp hβ
    have hS : hasSimpleWaistTrace Γ b.val :=
      (originalCurveOfNative_simple_iff AC hs X W l b).mp (H.planar_simple _ U hU)
    have hLen : pslWaistLength b.val ≤ S := (originalCurveOfNative_length AC hs X W l b).symm.trans_le hL
    obtain ⟨y,hy,hY⟩ := originalMovingPants_chamber AC Cuts hg X S l ⟨readCurve b,hβ⟩
    have hy' := (originalMovingPantsCut_open_iff AC hs X W l S b hβ y).mp hy
    have hQ := (nativeTwoCuspPantsRoot_iff_original_side AC Cuts hs hg X W l b
      y hy' hS S hLen).mpr ⟨hβ,hY⟩
    refine ⟨b.val,b.property.1.1,⟨b.property.1,b.property.2,hS,hLen⟩,?_,
      wpWaistRoot b y hy',rfl,hQ,?_⟩
    · intro he
      exact hNe (((originalCurveOfNative_eq_iff AC hs X W l a b).mpr he).trans hb)
    · rw [wpGap_eq_original AC Cuts hs hg X W l S a b x y hx hy' hγ hβ hX hY,hSame]
      exact hNear

/-- The native Borel event reads exactly the original good-pants bin
on this WP surface, for every representative of its primitive class. -/
theorem nativeGoodPantsEvent_iff_original (R : ℝ) (I : Set ℝ) (a : PSL2) :
    (Γ,a) ∈ nativeGoodPantsEvent S R I ↔
      ∃ ha : IsPrimitiveIn (Γ).val.group a ∧ IsAxial a,
        readCurve ⟨a,ha⟩ ∈ originalMovingGoodBin AC Cuts hg X S l R I := by
  constructor
  · rintro ⟨ha,hI,p,hp,hType,hTube,hClose⟩
    let b : NativeAxialPrimitive Γ := ⟨a,ha.1,ha.2.1⟩
    obtain ⟨x,hx,rfl⟩ := root_at_original b p hp
    obtain ⟨hγ,hX⟩ := (nativeTwoCuspPantsRoot_iff_original_side AC Cuts hs hg X W l b
      x hx ha.2.2.1 S ha.2.2.2).mp hType
    refine ⟨b.property,(mem_originalMovingGoodBin AC Cuts hg X S l R I (readCurve b)).mpr
      ⟨(originalCurveOfNative_length AC hs X W l b).symm ▸ hI,hγ,?_,?_⟩⟩
    · refine ⟨x,(originalMovingPantsCut_open_iff AC hs X W l S b hγ x).mpr hx,hX,?_⟩
      exact not_not.mp (fun hn => hTube ((wpTube_iff_not_inj AC hs X W l S b x hx hγ R).mpr hn))
    · intro β hNe
      by_contra! hNear
      exact hClose ((nativeTooClose_iff_original AC Cuts hs hg X W l S b x hx hγ hX R).mpr
        ⟨β,hNe,hNear⟩)
  · rintro ⟨ha,h⟩
    let b : NativeAxialPrimitive Γ := ⟨a,ha⟩
    obtain ⟨hI,hγ,hGood⟩ := (mem_originalMovingGoodBin AC Cuts hg X S l R I (readCurve b)).mp h
    obtain ⟨hL,U,hU,_⟩ := (H.mem_shortPlanar X 2 S (readCurve b)).mp hγ
    have hS : hasSimpleWaistTrace Γ a :=
      (originalCurveOfNative_simple_iff AC hs X W l b).mp (H.planar_simple _ U hU)
    have hLen : pslWaistLength a ≤ S := (originalCurveOfNative_length AC hs X W l b).symm.trans_le hL
    obtain ⟨x,hx,hX,hInj⟩ := hGood.1
    have hx' := (originalMovingPantsCut_open_iff AC hs X W l S b hγ x).mp hx
    refine ⟨⟨ha.1,ha.2,hS,hLen⟩,(originalCurveOfNative_length AC hs X W l b) ▸ hI,
      wpWaistRoot b x hx',rfl,?_,?_,?_⟩
    · exact (nativeTwoCuspPantsRoot_iff_original_side AC Cuts hs hg X W l b x hx' hS S hLen).mpr ⟨hγ,hX⟩
    · exact fun h => (wpTube_iff_not_inj AC hs X W l S b x hx' hγ R).mp h hInj
    · intro hClose
      obtain ⟨β,hNe,hNear⟩ :=
        (nativeTooClose_iff_original AC Cuts hs hg X W l S b x hx' hγ hX R).mp hClose
      exact (hGood.2 β hNe).not_ge hNear

end Geometry

/-- The actual WP good-pants bin cardinality is Borel. The SL lift serves
only for the identification of each physical surface. -/
theorem measurable_originalMovingGoodBin_card
    {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
    {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H}
    {T : MulticurveTopology.{u,v,w,z} G H}
    (AC : AmbientCurveCompatibility A T) (Cuts : ActualCutRealizationData A T AC.complete_domain)
    {g n : ℕ} (hs : WP.Stable g n) (hg : 1 ≤ g) (W : SourceBundle A AC.complete_domain)
    (l : (X : G.Moduli g n (fun _ => 0)) → SL2Lift (sourceDeck (A.model g n X).surface))
    (S R : ℝ) (I : Set ℝ) (hI : MeasurableSet I) :
    Measurable (fun X : G.Moduli g n (fun _ => 0) =>
      (originalMovingGoodBin AC Cuts hg X S (l X) R I).card) :=
  measurable_originalMovingGoodBin_card_of_native_event AC hs W Cuts hg l S R I
    (nativeGoodPantsEvent S R I) (measurableSet_nativeGoodPantsEvent S R I hI)
    (fun X a => nativeGoodPantsEvent_iff_original AC Cuts hs hg X W (l X) S R I a)

end WP.V5.Stage1.LiteralCutTransplant
