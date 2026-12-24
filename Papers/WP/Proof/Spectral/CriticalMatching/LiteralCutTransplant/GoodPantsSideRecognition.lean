import Papers.WP.Proof.Spectral.CriticalMatching.LiteralCutTransplant.GoodPantsBorelEvent
import Papers.WP.Proof.Spectral.CriticalMatching.NativePantsCatalogue.PeripheralCatalogue
import Papers.WP.Proof.Spectral.CriticalMatching.NativePantsEnds.NativeGenusCusps
import Papers.WP.Proof.Spectral.Funnel.NativePantsTopology.PantsTopologyReduction
import Papers.WP.Proof.Topology.Classical.RetainedStandardPantsChart
import Papers.WP.Proof.Local.ActualNativeCutFibre.Effective
import Papers.WP.Proof.Geometry.NativeQuotientGeometry.Complete
import Papers.WP.Proof.Local.ConformalWitness.CuspDiskFamily.NativePointArea

/-! The intrinsic area and cusp labels on a literal one-waist cut
recognize the actual twice-punctured disk side. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false

open Set MeasureTheory Metric
open scoped UpperHalfPlane MatrixGroups ENNReal Classical Pointwise

namespace WP.V5.Stage1.LiteralCutTransplant

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.BasedCarrier WP.V5.Local.WindowGroup
open WP.V5.Local.ConformalWitness.ScreenedFiniteCap WP.V5.Local.WordGraphBorel
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.NativeQuotient WP.V5.ActualCutFibre WP.V5.Stage1
open WP.V5.Task2.CriticalMoving.Joint (liftHomeomorph)
open WP.Geometry.HyperbolicModel.PrimitiveAxisBridge WP.Geometry.HyperbolicModel.FiniteCut
open WP.Geometry.HyperbolicModel.ConvexDomain WP.Geometry.HyperbolicCusps
open WP.External.PantsCluster WP.External.HyperbolicPacking
open WP.V5.Stage1.NativePantsCatalogue WP.V5.Spectral.NativePantsBoundaryProof

local notation "SLarea" => WP.Geometry.HyperbolicModel.OrbitSurface.area
local notation "SLprojEq" => WP.Geometry.HyperbolicModel.OrbitSurface.projection_eq_iff
local notation "SLπ" => WP.Geometry.HyperbolicModel.OrbitSurface.projection

section Rooting

variable (p : WaistSideRoot) (l : SL2Lift (Deck p.val.1.1))
  [IsCancelSMul l.group ℍ]

/-- The axial representative read in the original native group. -/
abbrev rootedOriginalPrimitive (hp : IsPrimitiveIn p.val.1.1.val.group p.val.1.2) :
    NativeAxialPrimitive p.val.1.1 :=
  ⟨p.val.1.2,hp,p.property.2.1⟩

/-- The physical single-waist cut of the decoded original class. -/
def rootedOriginalCut (hp : IsPrimitiveIn p.val.1.1.val.group p.val.1.2) :
    Finset (Classes.Primitive l.group) :=
  {nativeAxialClass p.val.1.1 l (rootedOriginalPrimitive p hp)}

theorem rootedOriginalCut_trace (hp : IsPrimitiveIn p.val.1.1.val.group p.val.1.2) :
    cutTrace l.group (rootedOriginalCut p l hp) = SLπ l.group '' axisSet p.val.1.2 := by
  rw [←nativeAxialClass_trace p.val.1.1 l (rootedOriginalPrimitive p hp)]
  ext x
  simp [cutTrace,rootedOriginalCut]

theorem nativeAxialClass_cutOpen (Γ : SurfaceGroup) (L : SL2Lift (Deck Γ))
    [IsCancelSMul L.group ℍ] (a : NativeAxialPrimitive Γ) :
    cutOpen L.group {nativeAxialClass Γ L a} = (translatedAxis Γ a.val)ᶜ := by
  let c := nativeAxialClass Γ L a
  have hTrace : cutTrace L.group {c} = SLπ L.group '' axisSet a.val := by
    rw [←nativeAxialClass_trace Γ L a]
    ext x
    simp [cutTrace,c]
  rw [cutOpen,upstairsCut,hTrace]
  congr 1
  ext x
  constructor
  · rintro ⟨y,hy,hyx⟩
    obtain ⟨d,hd⟩ := (SLprojEq L.group y x).mp hyx
    exact mem_iUnion.mpr ⟨L.equivalence d,y,hy,(lift_action _ L d y).trans hd⟩
  · intro hx
    obtain ⟨g,y,hy,h⟩ := mem_iUnion.mp hx
    let d := L.equivalence.symm g
    have hAct : (g : PSL2) • y = (d : SL(2,ℝ)) • y := by
      simpa only [d,MulEquiv.apply_symm_apply] using lift_action _ L d y
    exact ⟨y,hy,(SLprojEq L.group y x).mpr ⟨d,hAct.symm.trans h⟩⟩

theorem rootedOriginalCut_open (hp : IsPrimitiveIn p.val.1.1.val.group p.val.1.2) :
    cutOpen l.group (rootedOriginalCut p l hp) = (translatedAxis p.val.1.1 p.val.1.2)ᶜ :=
  nativeAxialClass_cutOpen p.val.1.1 l (rootedOriginalPrimitive p hp)

theorem rootedOriginalCut_mem_open (hp : IsPrimitiveIn p.val.1.1.val.group p.val.1.2) :
    p.val.2 ∈ cutOpen l.group (rootedOriginalCut p l hp) :=
  (rootedOriginalCut_open p l hp).symm ▸ p.property.2.2

theorem rootedOriginalCut_component (hp : IsPrimitiveIn p.val.1.1.val.group p.val.1.2) :
    cutComponent l.group (rootedOriginalCut p l hp) p.val.2 = waistLiftSide p := by
  unfold cutComponent waistLiftSide
  rw [rootedOriginalCut_open]

theorem rootedOriginalCut_simple (hp : IsPrimitiveIn p.val.1.1.val.group p.val.1.2)
    (hs : hasSimpleWaistTrace p.val.1.1 p.val.1.2) :
    ∀ c ∈ rootedOriginalCut p l hp,
      InjOn (SLπ l.group ∘ (Classes.representative l.group c).axis) (Ico 0 (Classes.length l.group c)) := by
  intro c hc
  have h := Finset.mem_singleton.mp hc
  subst c
  exact (nativeAxialClass_simple_iff p.val.1.1 l (rootedOriginalPrimitive p hp)).mp hs

theorem rootedOriginalCut_disjoint (hp : IsPrimitiveIn p.val.1.1.val.group p.val.1.2) :
    ∀ c ∈ rootedOriginalCut p l hp, ∀ d ∈ rootedOriginalCut p l hp, c ≠ d →
      Disjoint (Classes.trace l.group c) (Classes.trace l.group d) := by
  intro c hc d hd hne
  exact (hne ((Finset.mem_singleton.mp hc).trans (Finset.mem_singleton.mp hd).symm)).elim

private theorem rootedOriginalCut_group (hp : IsPrimitiveIn p.val.1.1.val.group p.val.1.2) :
    waistSideGroup p = cutSurface p.val.1.1 l (rootedOriginalCut p l hp) p.val.2 := by
  let Γ := p.val.1.1
  let F := rootedOriginalCut p l hp
  let z := p.val.2
  have hC : cutComponent l.group F z = waistLiftSide p := rootedOriginalCut_component p l hp
  apply Subtype.ext
  apply states_eq_of_groups_eq
  ext a
  change a ∈ waistSideStabilizer p ↔
    a ∈ ((cutStabilizer Γ l F z).map Γ.val.group.subtype)
  constructor
  · rintro ⟨g,hg,rfl⟩
    let d := l.equivalence.symm g
    have hAction : (fun x : ℍ => d • x) = fun x : ℍ => (g : PSL2) • x := by
      funext x
      change (d : SL(2,ℝ)) • x = (g : PSL2) • x
      simpa only [d,MulEquiv.apply_symm_apply] using (lift_action _ l d x).symm
    refine ⟨l.equivalence d,(cutStabilizer_mem Γ l F z d).mpr ?_,?_⟩
    · change (fun x : ℍ => d • x) '' cutComponent l.group F z = cutComponent l.group F z
      rw [hAction,hC]
      exact hg
    · simp only [d,MulEquiv.apply_symm_apply]
      rfl
  · rintro ⟨g,hg,rfl⟩
    let d := l.equivalence.symm g
    have hAction : (fun x : ℍ => d • x) = fun x : ℍ => (g : PSL2) • x := by
      funext x
      change (d : SL(2,ℝ)) • x = (g : PSL2) • x
      simpa only [d,MulEquiv.apply_symm_apply] using (lift_action _ l d x).symm
    have hg' : l.equivalence d ∈ cutStabilizer Γ l F z := by
      rw [show l.equivalence d = g from l.equivalence.apply_symm_apply g]
      exact hg
    have hd := (cutStabilizer_mem Γ l F z d).mp hg'
    change (fun x : ℍ => d • x) '' cutComponent l.group F z = cutComponent l.group F z at hd
    rw [hAction,hC] at hd
    exact ⟨g,hd,rfl⟩

variable [DiscreteTopology l.group]

private theorem rootedOriginalCut_area (hp : IsPrimitiveIn p.val.1.1.val.group p.val.1.2) :
    waistOpenSideArea p.val.1.1 p.val.1.2 p.val.2 =
      SLarea (pieceGroup l.group (rootedOriginalCut p l hp) p.val.2)
        (componentOrbitImage l.group (rootedOriginalCut p l hp) p.val.2) := by
  let Γ := p.val.1.1
  let a := p.val.1.2
  let z := p.val.2
  let F := rootedOriginalCut p l hp
  let U := ambientComponentImage l.group F z
  let e := liftHomeomorph Γ l
  have hC := rootedOriginalCut_component p l hp
  have hU : e '' U = waistOpenSide Γ a z := by
    ext q
    obtain ⟨y,rfl⟩ := projection_surjective Γ q
    rw [←sameWaistSide_iff_native_component Γ l a hp.1 p.property.2.1 z y]
    constructor
    · rintro ⟨_,⟨x,hx,rfl⟩,he⟩
      change projection Γ x = projection Γ y at he
      obtain ⟨g,hg⟩ := (projection_eq_iff Γ y x).mp he.symm
      exact ⟨g.val,g.property,(clearWaistChord_iff_lift_component Γ a p.property.2.1 z _).mpr
        (by
          change g • y ∈ waistLiftSide p
          rw [hg,← hC]
          exact hx)⟩
    · rintro ⟨g,hg,h⟩
      let b : Deck Γ := ⟨g,hg⟩
      have hx : b • y ∈ cutComponent l.group F z := hC.symm ▸
        (clearWaistChord_iff_lift_component Γ a p.property.2.1 z _).mp h
      exact ⟨SLπ l.group (b • y),⟨b • y,hx,rfl⟩,projection_smul Γ b y⟩
  have hM := waistOpenSide_measurableSet Γ l a hp.1 p.property.2.1 z
  have hA := (WP.V5.Local.ConformalWitness.CuspDiskFamily.actual_lift_area_preserving Γ l).measure_preimage hM.nullMeasurableSet
  change SLarea l.group (e ⁻¹' waistOpenSide Γ a z) = WP.V5.Local.Representation.area Γ (waistOpenSide Γ a z) at hA
  rw [←hU,preimage_image_eq _ e.injective,hU] at hA
  rw [waistOpenSideArea_eq_area Γ l a hp.1 p.property.2.1 z,←hA]
  change SLarea l.group (ambientComponentImage l.group F z) = _
  rw [←ambientMap_image_component l.group F z]
  exact ambientMap_area_image l.group F z _ (componentOrbitImage_open l.group F z).measurableSet subset_rfl

private theorem rootedOriginalCut_cusps (hp : IsPrimitiveIn p.val.1.1.val.group p.val.1.2)
    (hf : SLarea l.group univ ≠ ⊤) (k : ℕ) :
    hasAtLeastCuspClasses (waistSideGroup p) k ↔
      k ≤ Nat.card (ParabolicCuspClass (pieceGroup l.group (rootedOriginalCut p l hp) p.val.2)) := by
  let Γ := p.val.1.1
  let F := rootedOriginalCut p l hp
  let z := p.val.2
  let L := cutLift Γ l F z
  have hL : L.group = pieceGroup l.group F z := cutLift_group Γ l F z
  let _ : DiscreteTopology L.group := hL ▸ (inferInstance : DiscreteTopology (pieceGroup l.group F z))
  let _ : IsCancelSMul L.group ℍ := hL ▸ (inferInstance : IsCancelSMul (pieceGroup l.group F z) ℍ)
  have hFinite := finite_finiteCutCuspClasses l.group F z (rootedOriginalCut_mem_open p l hp) hf
  let _ : Finite (ParabolicCuspClass L.group) := hL.symm ▸ hFinite
  let _ := Fintype.ofFinite (ParabolicCuspClass L.group)
  let e : Fin (Nat.card (ParabolicCuspClass L.group)) ≃ ParabolicCuspClass L.group :=
    (Fintype.equivFinOfCardEq (Nat.card_eq_fintype_card (α := ParabolicCuspClass L.group)).symm).symm
  obtain ⟨Q⟩ := exists_peripheralSystem_of_cusp_equiv (cutSurface Γ l F z) L _ e
  have hh := hasAtLeastCuspClasses_iff_of_peripherals (cutSurface Γ l F z) k Q
  rw [hL] at hh
  simpa only [rootedOriginalCut_group p l hp] using hh

/-- The Borel root tests read the exact intrinsic finite-cut area and cusp
count of this same closed chamber. -/
theorem nativeTwoCuspPantsRoot_iff_cut (hp : IsPrimitiveIn p.val.1.1.val.group p.val.1.2)
    (hs : hasSimpleWaistTrace p.val.1.1 p.val.1.2) (hf : SLarea l.group univ ≠ ⊤) :
    let Q := OriginalBD.borderedGeometry l.group (rootedOriginalCut p l hp) p.val.2
      (rootedOriginalCut_mem_open p l hp) hf (rootedOriginalCut_simple p l hp hs)
      (rootedOriginalCut_disjoint p l hp)
    nativeTwoCuspPantsRoot p ↔ Q.surface.area univ = ENNReal.ofReal (2 * Real.pi) ∧ Q.cusps = 2 := by
  dsimp only
  let F := rootedOriginalCut p l hp
  let z := p.val.2
  let hz := rootedOriginalCut_mem_open p l hp
  let hss := rootedOriginalCut_simple p l hp hs
  let hd := rootedOriginalCut_disjoint p l hp
  change nativeTwoCuspPantsRoot p ↔
    canonicalArea (pieceGroup l.group F z) (pieceDomain l.group F z) univ =
          ENNReal.ofReal (2 * Real.pi) ∧
      Nat.card (ParabolicCuspClass (pieceGroup l.group F z)) = 2
  rw [canonicalArea_univ _ _ (pieceDomain_invariant l.group F z) (pieceDomain_closed l.group F z),
    pieceDomain_area_eq_interior l.group F z hz,←rootedOriginalCut_area p l hp]
  unfold nativeTwoCuspPantsRoot
  rw [rootedOriginalCut_cusps p l hp hf 2,rootedOriginalCut_cusps p l hp hf 3]
  let k := Nat.card (ParabolicCuspClass (pieceGroup l.group F z))
  change (_ ∧ 2 ≤ k ∧ ¬ 3 ≤ k) ↔ (_ ∧ k = 2)
  constructor
  · rintro ⟨hA,h2,h3⟩
    exact ⟨hA,by omega⟩
  · rintro ⟨hA,h2⟩
    exact ⟨hA,by omega,by omega⟩

private theorem rootedOriginalCut_boundary_pos
    (hp : IsPrimitiveIn p.val.1.1.val.group p.val.1.2)
    (hs : hasSimpleWaistTrace p.val.1.1 p.val.1.2) :
    0 < Nat.card (ConnectedComponents
      (boundary (pieceGroup l.group (rootedOriginalCut p l hp) p.val.2)
        (pieceDomain l.group (rootedOriginalCut p l hp) p.val.2))) := by
  let F := rootedOriginalCut p l hp
  let z := p.val.2
  let hz := rootedOriginalCut_mem_open p l hp
  let G := pieceGroup l.group F z
  let D := pieceDomain l.group F z
  have hD : D.Nonempty := ⟨z,subset_closure (mem_cutComponent l.group F z hz)⟩
  have hProper : D ≠ univ := by
    intro h
    let c := nativeAxialClass p.val.1.1 l (rootedOriginalPrimitive p hp)
    let u := Classes.representative l.group c
    have hIn : u.axis 0 ∈ cutComponent l.group F z := by
      rw [←pieceDomain_interior_eq_component l.group F z hz,show pieceDomain l.group F z = univ from h,
        interior_univ]
      trivial
    exact (cutComponent_subset l.group F z hIn)
      ⟨c,Finset.mem_singleton_self _,u.axis 0,mem_range_self _,rfl⟩
  let _ : PathConnectedSpace ℍ := WP.Geometry.HyperbolicModel.Axial.CyclicCoordinates.planeCoordinates.symm.pathConnectedSpace
  have hFront : (frontier D).Nonempty := by
    by_contra h
    exact hProper ((isClopen_iff_frontier_eq_empty.mpr (Set.not_nonempty_iff_eq_empty.mp h)).eq_univ hD)
  obtain ⟨x,hx⟩ := hFront
  have hxD : x ∈ D := (pieceDomain_closed l.group F z).frontier_subset hx
  have hxB : SLπ G x ∈ frontier (imageDomain G D) := by
    rw [←show SLπ G ⁻¹' frontier (imageDomain G D) = frontier D from
      preimage_frontier G D (pieceDomain_invariant l.group F z)] at hx
    exact hx
  let y : boundary G D := ⟨⟨SLπ G x,x,hxD,rfl⟩,hxB⟩
  let _ : Nonempty (ConnectedComponents (boundary G D)) := ⟨ConnectedComponents.mk y⟩
  let _ : Finite (ConnectedComponents (boundary G D)) :=
    finite_cut_boundary_components l.group F (rootedOriginalCut_simple p l hp hs)
      (rootedOriginalCut_disjoint p l hp) z hz
  exact Nat.card_pos

/-- On a physical singleton cut, area (2pi) and the two actual parabolic
classes characterize the whole boundary-aware pants topology with this
same area. -/
theorem nativeTwoCuspPantsRoot_iff_cut_pants (hp : IsPrimitiveIn p.val.1.1.val.group p.val.1.2)
    (hs : hasSimpleWaistTrace p.val.1.1 p.val.1.2) (hf : SLarea l.group univ ≠ ⊤) :
    let Q := OriginalBD.borderedGeometry l.group (rootedOriginalCut p l hp) p.val.2
      (rootedOriginalCut_mem_open p l hp) hf (rootedOriginalCut_simple p l hp hs)
      (rootedOriginalCut_disjoint p l hp)
    nativeTwoCuspPantsRoot p ↔ HasPantsTopology Q ∧ Q.surface.area univ = ENNReal.ofReal (2 * Real.pi) := by
  dsimp only
  let F := rootedOriginalCut p l hp
  let z := p.val.2
  let hz := rootedOriginalCut_mem_open p l hp
  let hss := rootedOriginalCut_simple p l hp hs
  let hd := rootedOriginalCut_disjoint p l hp
  let Q := OriginalBD.borderedGeometry l.group F z hz hf hss hd
  change _ ↔ HasPantsTopology Q ∧ Q.surface.area univ = ENNReal.ofReal (2 * Real.pi)
  have hIff : nativeTwoCuspPantsRoot p ↔
      Q.surface.area univ = ENNReal.ofReal (2 * Real.pi) ∧ Q.cusps = 2 :=
    nativeTwoCuspPantsRoot_iff_cut p l hp hs hf
  rw [hIff]
  constructor
  · rintro ⟨hA,hC⟩
    refine ⟨?_,hA⟩
    have hb : 0 < Q.boundaries := rootedOriginalCut_boundary_pos p l hp hs
    have h := hA
    rw [Q.gauss_bonnet] at h
    have hreal : 2 * Real.pi * (Q.negativeEuler : ℝ) = 2 * Real.pi :=
      (ENNReal.ofReal_eq_ofReal_iff (by positivity) (by positivity)).mp h
    have hn : Q.negativeEuler = 1 := by
      have : (Q.negativeEuler : ℝ) = 1 := by nlinarith [Real.pi_pos]
      exact_mod_cast this
    have hEuler := Q.euler_eq
    have hG : Q.genus = 0 := by omega
    have hB : Q.boundaries = 1 := by omega
    obtain ⟨physical,E,hE⟩ := actual_finitecut_pants_boundary_chart l.group F z hz hf hss hd hG hC hB
    exact (hasPantsTopology_iff_retainedChart Q physical E hE).mpr
      (WP.Topology.Classical.retained_standard_pants_boundary_chart physical)
  · rintro ⟨hP,hA⟩
    have hb : Q.boundaries = 1 := WP.Critical.PantsCluster.actual_pants_boundaries_eq_one Q hP
      (IntrinsicBoundary.boundaryRealization l.group F z hz hf hss hd)
    have hh := WP.V5.Stage1.NativePantsEnds.native_genus_zero_two_cusps
      l.group F z hz hf hss hd hP hb hA
    exact ⟨hA,hh.2⟩

/-- The original finite side with k=j+2 cusps and area 2π(k−1)
has genus zero and exactly one boundary on its actual singleton cut. -/
theorem rootedOriginalCut_planar_of_area_and_cusps
    (hp : IsPrimitiveIn p.val.1.1.val.group p.val.1.2)
    (hs : hasSimpleWaistTrace p.val.1.1 p.val.1.2) (hf : SLarea l.group univ ≠ ⊤)
    (j : ℕ) (hArea : waistOpenSideArea p.val.1.1 p.val.1.2 p.val.2 =
      ENNReal.ofReal (2 * Real.pi * ((j : ℝ) + 1)))
    (hCusps : hasAtLeastCuspClasses (waistSideGroup p) (j + 2) ∧
      ¬ hasAtLeastCuspClasses (waistSideGroup p) (j + 3)) :
    let Q := OriginalBD.borderedGeometry l.group (rootedOriginalCut p l hp) p.val.2
      (rootedOriginalCut_mem_open p l hp) hf (rootedOriginalCut_simple p l hp hs)
      (rootedOriginalCut_disjoint p l hp)
    Q.genus = 0 ∧ Q.cusps = j + 2 ∧ Q.boundaries = 1 ∧
      Q.surface.area univ = ENNReal.ofReal (2 * Real.pi * ((j : ℝ) + 1)) := by
  dsimp only
  let F := rootedOriginalCut p l hp
  let z := p.val.2
  let hz := rootedOriginalCut_mem_open p l hp
  let hss := rootedOriginalCut_simple p l hp hs
  let hd := rootedOriginalCut_disjoint p l hp
  let Q := OriginalBD.borderedGeometry l.group F z hz hf hss hd
  have hA : Q.surface.area univ = ENNReal.ofReal (2 * Real.pi * ((j : ℝ) + 1)) := by
    change canonicalArea (pieceGroup l.group F z) (pieceDomain l.group F z) univ = _
    rw [canonicalArea_univ _ _ (pieceDomain_invariant l.group F z) (pieceDomain_closed l.group F z),
      pieceDomain_area_eq_interior l.group F z hz, ← rootedOriginalCut_area p l hp]
    exact hArea
  rw [rootedOriginalCut_cusps p l hp hf (j + 2), rootedOriginalCut_cusps p l hp hf (j + 3)] at hCusps
  let k := Nat.card (ParabolicCuspClass (pieceGroup l.group F z))
  change j + 2 ≤ k ∧ ¬ j + 3 ≤ k at hCusps
  have hC : Q.cusps = j + 2 := by
    change k = _
    omega
  have hB : 0 < Q.boundaries := rootedOriginalCut_boundary_pos p l hp hs
  have hEu := hA
  rw [Q.gauss_bonnet] at hEu
  have hR : 2 * Real.pi * (Q.negativeEuler : ℝ) =
      2 * Real.pi * ((j : ℝ) + 1) :=
    (ENNReal.ofReal_eq_ofReal_iff (by positivity) (by positivity)).mp hEu
  have hN : Q.negativeEuler = j + 1 := by
    have hR' := mul_left_cancel₀ (show 2 * Real.pi ≠ 0 by positivity) hR
    exact_mod_cast hR'
  have hEuler := Q.euler_eq
  change Q.genus = 0 ∧ Q.cusps = j + 2 ∧ Q.boundaries = 1 ∧ _
  exact ⟨by omega,hC,by omega,hA⟩

end Rooting
end WP.V5.Stage1.LiteralCutTransplant
