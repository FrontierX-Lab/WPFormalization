import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.SmallCapSide
import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.IntrinsicCoreArea
import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.NativeCutCandidate
import Papers.WP.Proof.Spectral.CriticalMatching.LiteralCutTransplant.GoodPantsSideRecognition
import Papers.WP.Proof.Topology.ActualFiniteCutSameImageCusps
import Papers.WP.Proof.Topology.ActualMarkedCutGraphConnected
import Papers.WP.Proof.Topology.IntrinsicCompletion.SlotTransport

/-! Identify the actual planar vertex of the finite-source one-waist cut
from intrinsic physical area and the actual cusp labels of the side. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false

open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups Classical ENNReal

namespace WP.V5.Local.ConformalWitness.ScreenedFiniteCap

open WP.V5.Local WP.V5.Local.Representation WP.V5.Stage1
open WP.V5.Stage1.LiteralCutTransplant WP.V5.Stage1.NativeQuotient
open WP.Geometry.HyperbolicModel.PrimitiveAxisBridge WP.Geometry.HyperbolicCusps
open WP.Geometry.HyperbolicModel.FiniteCut
open GlobalFactory MarkedCut RegionCompletion IntrinsicBoundary
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortIntrinsicRegionGeometry WP.External.ShortIntrinsicCompletionGeometry
open WP.Critical.CutGraphData WP.RandomGeometry

local notation "SLπ" => WP.Geometry.HyperbolicModel.OrbitSurface.projection
local notation "SLarea" => WP.Geometry.HyperbolicModel.OrbitSurface.area

variable (p : WaistSideRoot) (l : SL2Lift (Deck p.val.1.1))
  [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]

omit [DiscreteTopology l.group] in
/-- The singleton tuple for the same physical waist has exactly the
original lift-complement selected by the root. -/
theorem orderedCut_eq_rootedOriginalCut
    (hp : IsPrimitiveIn p.val.1.1.val.group p.val.1.2)
    (κ : Fin 1 → Classes.Primitive l.group)
    (hκ : κ 0 = nativeAxialClass p.val.1.1 l (rootedOriginalPrimitive p hp)) :
    orderedCut l.group κ = rootedOriginalCut p l hp := by
  ext d
  have hAll : κ = fun _ => κ 0 := funext fun i => congrArg κ (Subsingleton.elim i 0)
  change d ∈ orderedCut l.group κ ↔ d ∈ rootedOriginalCut p l hp
  rw [hAll]
  simp [orderedCut,rootedOriginalCut,hκ]

/-- Area and cusp cardinality identify the actual cut component containing
this root, even when the original waist is given by its recorded tuple. -/
theorem original_cut_root_planar_vertex
    (hp : IsPrimitiveIn p.val.1.1.val.group p.val.1.2)
    (hs : hasSimpleWaistTrace p.val.1.1 p.val.1.2) (hf : SLarea l.group univ ≠ ⊤)
    {n : ℕ} (β : Fin n ≃ ParabolicCuspClass l.group) (j : ℕ)
    (hArea : waistOpenSideArea p.val.1.1 p.val.1.2 p.val.2 =
      ENNReal.ofReal (2 * Real.pi * ((j : ℝ) + 1)))
    (hC : hasAtLeastCuspClasses (waistSideGroup p) (j + 2) ∧
      ¬ hasAtLeastCuspClasses (waistSideGroup p) (j + 3))
    (κ : Fin 1 → Classes.Primitive l.group) (hi : Function.Injective κ)
    (hks : ∀ i, InjOn (SLπ l.group ∘ (Classes.representative l.group (κ i)).axis)
      (Ico 0 (Classes.length l.group (κ i))))
    (hkd : ∀ i j, i ≠ j → Disjoint (Classes.trace l.group (κ i)) (Classes.trace l.group (κ j)))
    (hκ : κ 0 = nativeAxialClass p.val.1.1 l (rootedOriginalPrimitive p hp))
    (hz : p.val.2 ∈ cutOpen l.group (orderedCut l.group κ)) :
    let D := cutData l.group κ hi hks hkd hf β
    let v := ConnectedComponents.mk (⟨SLπ l.group p.val.2,hz⟩ : complement l.group (orderedCut l.group κ))
    let a := componentEquiv l.group κ hi hks hkd hf β v
    D.genus a = 0 ∧ cuspCount D a = j + 2 ∧ D.components = 2 := by
  dsimp only
  let F := orderedCut l.group κ
  let D := cutData l.group κ hi hks hkd hf β
  let e := componentEquiv l.group κ hi hks hkd hf β
  let z := p.val.2
  have hF : F = rootedOriginalCut p l hp := orderedCut_eq_rootedOriginalCut p l hp κ hκ
  let v := ConnectedComponents.mk (⟨SLπ l.group z,hz⟩ : complement l.group F)
  let a := e v
  let w := GlobalFactory.lift l.group F v
  let hw := lift_mem l.group F v
  let hSF := orderedCut_simple l.group κ hks
  let hDF := orderedCut_disjoint l.group κ hkd
  have hΩ : componentImage l.group F v = ambientComponentImage l.group F z := by
    apply ambient_images_eq_of_meet l.group F w z hw
    exact ⟨SLπ l.group z, (componentImage_iff l.group F v _).mpr rfl,
      z,mem_cutComponent l.group F z hz,rfl⟩
  have hQ := rootedOriginalCut_planar_of_area_and_cusps p l hp hs hf j hArea hC
  let Q := OriginalBD.borderedGeometry l.group F z hz hf hSF hDF
  have hNum (J : Finset (Classes.Primitive l.group)) (hJ : J = rootedOriginalCut p l hp)
      (hZ : z ∈ cutOpen l.group J)
      (hSJ : ∀ c ∈ J, InjOn (SLπ l.group ∘ (Classes.representative l.group c).axis)
         (Ico 0 (Classes.length l.group c)))
      (hDJ : ∀ c ∈ J, ∀ d ∈ J, c ≠ d → Disjoint (Classes.trace l.group c) (Classes.trace l.group d)) :
      let R := OriginalBD.borderedGeometry l.group J z hZ hf hSJ hDJ
      R.cusps = j+2 ∧ R.boundaries = 1 ∧
        R.surface.area univ = ENNReal.ofReal (2 * Real.pi * ((j : ℝ) + 1)) := by
    subst J
    exact hQ.2
  have hNumbers : Q.cusps = j+2 ∧ Q.boundaries = 1 ∧
      Q.surface.area univ = ENNReal.ofReal (2 * Real.pi * ((j : ℝ) + 1)) :=
    hNum F hF hz hSF hDF
  have hCnum := cusp_fiber_card_eq_of_sameImage l.group κ hi hks hkd hf β v F z hz hSF hDF hΩ
  have hCusp : cuspCount D a = j + 2 := by
    change Fintype.card {i : Fin n // D.cuspVertex i = a} = _
    rw [← Nat.card_eq_fintype_card]
    exact hCnum.trans hNumbers.1
  let P₁ := intrinsicPiece l.group F w hw hf hSF hDF
  let P₂ := intrinsicPiece l.group F z hz hf hSF hDF
  have hImage : P₁.point '' intrinsicInterior P₁.model =
      P₂.point '' intrinsicInterior P₂.model := by
    change closedPieceAmbientMap l.group F w ''
        intrinsicInterior (OriginalBD.borderedGeometry l.group F w hw hf hSF hDF) =
      closedPieceAmbientMap l.group F z ''
        intrinsicInterior (OriginalBD.borderedGeometry l.group F z hz hf hSF hDF)
    rw [ambient_image_interior,ambient_image_interior]
    exact hΩ
  let E := sameImageCompletion l.group F F w z hf hw hz hSF hDF hSF hDF hImage
  have hBnum : P₁.model.boundaries = Q.boundaries := by
    change P₁.model.boundaries = P₂.model.boundaries
    simpa only [Fintype.card_fin] using
      Fintype.card_congr (WP.V5.Stage1.IntrinsicCompletion.slotEquiv E)
  have hB : degree D a = 1 := by
    have h₀ := Fintype.card_congr (halfSideEquiv l.group κ hi hks hkd hf β a)
    change _ = degree D a at h₀
    rw [Fintype.card_fin] at h₀
    have h₁ : (pieceAt l.group κ hi hks hkd hf β a).model.boundaries = P₁.model.boundaries := by
      change (GlobalFactory.piece l.group F hf hSF hDF (e.symm a)).model.boundaries = _
      rw [show e.symm a = v from e.symm_apply_apply v]
      rfl
    exact h₀.symm.trans (h₁.trans (hBnum.trans hNumbers.2.1))
  have hAreaReal := native_cut_component_area_real l.group κ hi hks hkd hf β a
  rw [show e.symm a = v from e.symm_apply_apply v,hΩ,boundaryCount_eq D a,hCusp,hB] at hAreaReal
  have hPhysical : SLarea l.group (ambientComponentImage l.group F z) = Q.surface.area univ :=
    canonical_area_interior l.group F z hz
  rw [Measure.real,hPhysical,hNumbers.2.2,ENNReal.toReal_ofReal (by positivity)] at hAreaReal
  have hGenus : D.genus a = 0 := by
    have hPos := Real.pi_pos
    push_cast at hAreaReal
    have hEq := mul_left_cancel₀ (show 2 * Real.pi ≠ 0 by positivity) hAreaReal
    have hZero : (D.genus a : ℝ) = 0 := by linarith
    exact_mod_cast hZero
  have hConn := cut_connected l.group κ hi hks hkd hf β
  have hTwo : D.components = 2 := by
    rcases OneEdgeCut.components_one_or_two D hConn with hOne | hTwo
    · have ha (x : Fin 1 × Fin 2) : D.edgeVertex x = a := by
        apply Fin.ext
        have hX : (D.edgeVertex x).val < D.components := (D.edgeVertex x).isLt
        have hA : a.val < D.components := a.isLt
        omega
      let ef : Fin 1 × Fin 2 ≃ {x : Fin 1 × Fin 2 // D.edgeVertex x = a} :=
        { toFun := fun x => ⟨x,ha x⟩
          invFun := Subtype.val
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      have hc : degree D a = 2 := by
        simpa only [Fintype.card_prod,Fintype.card_fin,one_mul,degree] using
          (Fintype.card_congr ef).symm
      exact ((by decide : (1 : ℕ) ≠ 2) (hB.symm.trans hc)).elim
    · exact hTwo
  exact ⟨hGenus,hCusp,hTwo⟩

/-- The original finite-area cut has its actual planar vertex and all
its original cusp labels, on the same physical side as the root. -/
theorem original_singleton_planarSide_of_cap_area_and_cusps
    (hp : IsPrimitiveIn p.val.1.1.val.group p.val.1.2)
    (hs : hasSimpleWaistTrace p.val.1.1 p.val.1.2) (hf : SLarea l.group univ ≠ ⊤)
    {n : ℕ} (β : Fin n ≃ ParabolicCuspClass l.group) (j : ℕ)
    (hArea : waistOpenSideArea p.val.1.1 p.val.1.2 p.val.2 =
      ENNReal.ofReal (2 * Real.pi * ((j : ℝ) + 1)))
    (hC : hasAtLeastCuspClasses (waistSideGroup p) (j + 2) ∧
      ¬ hasAtLeastCuspClasses (waistSideGroup p) (j + 3)) :
    let c := nativeAxialClass p.val.1.1 l (rootedOriginalPrimitive p hp)
    let hc := (nativeAxialClass_simple_iff p.val.1.1 l (rootedOriginalPrimitive p hp)).mp hs
    let D := singletonWaistCutData l.group c hc hf β
    ∃ U : Finset (Fin n), D.PlanarSide 0 U ∧ U.card = j + 2 := by
  dsimp only
  let c := nativeAxialClass p.val.1.1 l (rootedOriginalPrimitive p hp)
  let hS := (nativeAxialClass_simple_iff p.val.1.1 l (rootedOriginalPrimitive p hp)).mp hs
  let κ : Fin 1 → Classes.Primitive l.group := fun _ => c
  let hi : Function.Injective κ := fun _ _ _ => Subsingleton.elim _ _
  let hks : ∀ i, InjOn (SLπ l.group ∘ (Classes.representative l.group (κ i)).axis)
      (Ico 0 (Classes.length l.group (κ i))) := fun _ => hS
  let hkd : ∀ i j, i ≠ j → Disjoint (Classes.trace l.group (κ i)) (Classes.trace l.group (κ j)) :=
    fun i j h => (h (Subsingleton.elim i j)).elim
  let F := orderedCut l.group κ
  let D := cutData l.group κ hi hks hkd hf β
  let e := componentEquiv l.group κ hi hks hkd hf β
  let z := p.val.2
  have hF : F = rootedOriginalCut p l hp := orderedCut_eq_rootedOriginalCut p l hp κ rfl
  have hz : z ∈ cutOpen l.group F := hF.symm ▸ rootedOriginalCut_mem_open p l hp
  let v := ConnectedComponents.mk (⟨SLπ l.group z,hz⟩ : complement l.group F)
  let a := e v
  obtain ⟨hGenus,hCusp,hTwo⟩ : D.genus a = 0 ∧ cuspCount D a = j + 2 ∧ D.components = 2 :=
    original_cut_root_planar_vertex p l hp hs hf β j hArea hC κ hi hks hkd rfl hz
  have hConn := cut_connected l.group κ hi hks hkd hf β
  refine ⟨D.cuspSet {a},OneEdgeCut.genus_zero_planarSide D hConn hTwo a hGenus,?_⟩
  let hLabels : ↥(D.cuspSet {a}) ≃ {i : Fin n // D.cuspVertex i = a} :=
    Equiv.subtypeEquivRight (fun i => by simp [WP.External.MulticurveCutData.cuspSet])
  have hCard := Fintype.card_congr hLabels
  rw [Fintype.card_coe] at hCard
  exact hCard.trans hCusp


section OriginalFricke

open WP.External WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource

universe u v w
variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H}
  {hcomplete : CompleteAmbient A} {B : SourceBundle A hcomplete}

/-- A genus-zero Fricke screen with j+2 inherited cusps and one retained
waist lies on the original open planar vertex of the finite-source cut. -/
theorem original_singleton_planarSide_of_fricke_screen
    {j : ℕ} {hsRef : WP.Stable 0 (j+3)}
    (ref : ClassicalWPTypeSource B 0 (j+3) hsRef)
    {Z : Set (Fin (j+3))} (σ : Set (TotalModuli ref.referencePeripheral Z))
    (d L t : ℝ)
    (lH : SL2Lift (Deck (waistSideGroup p)))
    (hScreen : frickeScreenedSide ref.referencePeripheral Z σ (j+2) d L t p)
    (hf : SLarea l.group univ ≠ ⊤)
    {n : ℕ} (β : Fin n ≃ ParabolicCuspClass l.group) :
    let c := nativeAxialClass p.val.1.1 l (rootedOriginalPrimitive p hScreen.1)
    let hc := (nativeAxialClass_simple_iff p.val.1.1 l (rootedOriginalPrimitive p hScreen.1)).mp hScreen.2.1
    let D := singletonWaistCutData l.group c hc hf β
    ∃ U : Finset (Fin n), D.PlanarSide 0 U ∧ U.card = j+2 := by
  dsimp only
  have hA := (actual_fricke_screened_cap_area_and_boundary ref σ p l lH (j+2) d L t hScreen).2.1
  have hAs : waistOpenSideArea p.val.1.1 p.val.1.2 p.val.2 =
      ENNReal.ofReal (2 * Real.pi * ((j : ℝ) + 1)) := by
    rw [hA]
    congr 2
    push_cast
    ring
  exact original_singleton_planarSide_of_cap_area_and_cusps p l hScreen.1 hScreen.2.1 hf β j
    hAs (by simpa only [Nat.add_assoc] using hScreen.2.2.2.2.1)

end OriginalFricke


section OriginalWP

open WP.External WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.RawFibre WP.V5.Stage1.TrueCutRecording WP.V5.Local.WindowGroup WP.V5.Local.WordGraphBorel
universe u v w
variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} (A : AmbientRealization H)
  (hc : CompleteAmbient A) {SB : SourceBundle A hc} (W0 : ClassicalWPSource SB)
  {g n : ℕ} (hs : WP.Stable g n) (X : G.Moduli g n (fun _ => 0))

local notation "B₀" => A.model g n X
local notation "Γ₀" => SB.group g n hs X
local notation "l₀" => CoherentLift.chosenSourceLift (BorderedGeometry.surface B₀)
local instance : DiscreteTopology (l₀).group := CoherentLift.source_lift_discrete (B₀).surface l₀
local instance : IsCancelSMul (l₀).group ℍ := CoherentLift.source_lift_free (B₀).surface l₀

/-- The actual rooted area and cusp labels place the decoded physical waist
in the original WP one-waist catalogue and the prescribed planar type. -/
theorem original_wp_cap_planar_window
    (a : NativeAxialPrimitive Γ₀) (z : ℍ) (hz : z ∉ translatedAxis Γ₀ a.val)
    (hSimple : hasSimpleWaistTrace Γ₀ a.val) (j : ℕ) (L : ℝ)
    (hL : pslWaistLength a.val ≤ L)
    (hArea : waistOpenSideArea Γ₀ a.val z = ENNReal.ofReal (2 * Real.pi * ((j : ℝ) + 1)))
    (hC : let p : WaistSideRoot := ⟨((Γ₀,a.val),z), a.property.1.1, a.property.2, hz⟩
      hasAtLeastCuspClasses (waistSideGroup p) (j+2) ∧
        ¬ hasAtLeastCuspClasses (waistSideGroup p) (j+3)) :
    ∃ σ : Window B₀ 1 L,
      nativeTuple B₀ (hc g n X) l₀ σ 0 = nativeAxialClass Γ₀ l₀ a ∧
      planarClass (j+2) (descriptor B₀ (hc g n X) l₀ (sourceCuspEquiv W0 g n hs X) σ) := by
  let p : WaistSideRoot := ⟨((Γ₀,a.val),z), a.property.1.1, a.property.2, hz⟩
  let c := nativeAxialClass Γ₀ l₀ a
  have hCsim := (nativeAxialClass_simple_iff Γ₀ l₀ a).mp hSimple
  have hLen : Classes.length (l₀).group c ≤ L := (nativeAxialClass_length Γ₀ l₀ a).trans_le hL
  obtain ⟨σ,hTuple,hDescriptor⟩ := original_simple_waist_window A hc W0 hs X c L hLen hCsim
  refine ⟨σ,hTuple,?_⟩
  rw [hDescriptor]
  exact original_singleton_planarSide_of_cap_area_and_cusps p l₀ a.property.1 hSimple
    (CoherentLift.source_lift_finite_area (B₀).surface (hc g n X) l₀)
    (sourceCuspEquiv W0 g n hs X) j hArea hC

end OriginalWP

end WP.V5.Local.ConformalWitness.ScreenedFiniteCap
