import Papers.WP.Proof.Geometry.CuspOpeningSameChamber
import Papers.WP.Proof.RandomGeometry.V5CuspOpening.ActualSelectedCutoff

/-! Use the identical upstairs chamber with the coherent lift chosen by the
spectral source. The two lifts act through the same native PSL group. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal
universe u v

namespace WP.V5.CuspOpening

open WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint
open WP.V5.ActualCutFibre WP.V5.Stage1.CoherentLift WP.V5.Stage1.ReferenceCutModel
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut
open WP.V5.Stage1.TrueCutRecording

private theorem identical_component_of_identical_cut_open
    (Gamma : SurfaceGroup) (l₀ l₁ : SL2Lift (Deck Gamma))
    (F₀ : Finset (Classes.Primitive l₀.group)) (F₁ : Finset (Classes.Primitive l₁.group)) (z : ℍ)
    (hOpen : cutOpen l₀.group F₀ = cutOpen l₁.group F₁) :
    cutComponent l₀.group F₀ z = cutComponent l₁.group F₁ z :=
  congrArg (fun U => connectedComponentIn U z) hOpen

private theorem effective_piece_group_eq_of_identical_cut_open
    (Gamma : SurfaceGroup) (l₀ l₁ : SL2Lift (Deck Gamma))
    (F₀ : Finset (Classes.Primitive l₀.group)) (F₁ : Finset (Classes.Primitive l₁.group)) (z : ℍ)
    (hOpen : cutOpen l₀.group F₀ = cutOpen l₁.group F₁) :
    (cutSurface Gamma l₀ F₀ z).val.group = (cutSurface Gamma l₁ F₁ z).val.group := by
  have hC := identical_component_of_identical_cut_open Gamma l₀ l₁ F₀ F₁ z hOpen
  ext a
  rw [cutSurface_mem,cutSurface_mem]
  constructor
  · rintro ⟨b,hb,rfl⟩
    let d := l₁.equivalence.symm (l₀.equivalence b)
    have he : l₁.equivalence d = l₀.equivalence b := l₁.equivalence.apply_symm_apply _
    refine ⟨d,?_,congrArg Subtype.val he⟩
    have hAct (x : ℍ) : d • x = b • x := by
      change (d : SL(2,ℝ)) • x = (b : SL(2,ℝ)) • x
      rw [← lift_action _ l₁ d,← lift_action _ l₀ b,he]
    change (fun w : ℍ => d • w) '' cutComponent l₁.group F₁ z = cutComponent l₁.group F₁ z
    change (fun w : ℍ => b • w) '' cutComponent l₀.group F₀ z = cutComponent l₀.group F₀ z at hb
    rwa [funext hAct,←hC]
  · rintro ⟨d,hd,rfl⟩
    let b := l₀.equivalence.symm (l₁.equivalence d)
    have he : l₀.equivalence b = l₁.equivalence d := l₀.equivalence.apply_symm_apply _
    refine ⟨b,?_,congrArg Subtype.val he⟩
    have hAct (x : ℍ) : b • x = d • x := by
      change (b : SL(2,ℝ)) • x = (d : SL(2,ℝ)) • x
      rw [← lift_action _ l₀ b,← lift_action _ l₁ d,he]
    change (fun w : ℍ => b • w) '' cutComponent l₀.group F₀ z = cutComponent l₀.group F₀ z
    change (fun w : ℍ => d • w) '' cutComponent l₁.group F₁ z = cutComponent l₁.group F₁ z at hd
    rwa [funext hAct,hC]

/-- An accepted native opening screen is unchanged if the same cut is
realized with the coherent lift of the actual spectral source. -/
theorem has_opening_cutoff_identical_cut_open_of_lifts
    (Gamma : SurfaceGroup) (l₀ l₁ : SL2Lift (Deck Gamma))
    [DiscreteTopology l₀.group] [IsCancelSMul l₀.group ℍ]
    [DiscreteTopology l₁.group] [IsCancelSMul l₁.group ℍ]
    (F₀ : Finset (Classes.Primitive l₀.group)) (F₁ : Finset (Classes.Primitive l₁.group))
    (z : ℍ) (hOpen : cutOpen l₀.group F₀ = cutOpen l₁.group F₁) (a E : ℝ≥0∞) :
    HasOpeningCutoff (pieceGroup l₀.group F₀ z)
        (OrbitSurface.projection (pieceGroup l₀.group F₀ z) '' pieceDomain l₀.group F₀ z) a E ↔
      HasOpeningCutoff (pieceGroup l₁.group F₁ z)
        (OrbitSurface.projection (pieceGroup l₁.group F₁ z) '' pieceDomain l₁.group F₁ z) a E := by
  let G₀ := cutSurface Gamma l₀ F₀ z
  let G₁ := cutSurface Gamma l₁ F₁ z
  let L₀ := cutLift Gamma l₀ F₀ z
  let L₁ := cutLift Gamma l₁ F₁ z
  let K := pieceDomain l₀.group F₀ z
  have hD : K = pieceDomain l₁.group F₁ z :=
    congrArg closure (identical_component_of_identical_cut_open Gamma l₀ l₁ F₀ F₁ z hOpen)
  have hG : G₀.val.group = G₁.val.group :=
    effective_piece_group_eq_of_identical_cut_open Gamma l₀ l₁ F₀ F₁ z hOpen
  have hC : G₀.val.group.map (MulAut.conj (1 : PSL2)).toMonoidHom = G₁.val.group := by
    rw [←hG]
    ext x
    simp [Subgroup.mem_map]
  let _ : IsCancelSMul G₀.val.group ℍ := native_free_of_torsionFree G₀.val.group G₀.property.2
  let _ : IsCancelSMul G₁.val.group ℍ := native_free_of_torsionFree G₁.val.group G₁.property.2
  let _ : DiscreteTopology L₀.group := lift_discrete G₀.val.group L₀
  let _ : DiscreteTopology L₁.group := lift_discrete G₁.val.group L₁
  let _ : IsCancelSMul L₀.group ℍ := lift_free G₀.val.group L₀
  let _ : IsCancelSMul L₁.group ℍ := lift_free G₁.val.group L₁
  let f := completeLiftedConjugacy G₀ G₁ L₀ L₁ 1 hC
  have hf (x : ℍ) : f (OrbitSurface.projection L₀.group x) =
      OrbitSurface.projection L₁.group ((1 : SL(2,ℝ)) • x) := by
    rw [completeLiftedConjugacy_projection,one_smul,one_smul]
  have hK : MeasurableSet (OrbitSurface.projection L₀.group '' K) := by
    apply (ConvexDomain.imageDomain_closed L₀.group K ?_ (pieceDomain_closed l₀.group F₀ z)).measurableSet
    intro γ x hx
    let d : pieceGroup l₀.group F₀ z := ⟨γ.val,cutLift_group Gamma l₀ F₀ z ▸ γ.property⟩
    exact pieceDomain_invariant l₀.group F₀ z d x hx
  have hImg : f '' (OrbitSurface.projection L₀.group '' K) =
      OrbitSurface.projection L₁.group '' K := by
    rw [image_image]
    apply image_congr
    intro x _
    simpa only [one_smul] using hf x
  have h := has_opening_cutoff_conjugate_iff L₀.group L₁.group f 1 hf
    (completeLiftedConjugacy_measurePreserving G₀ G₁ L₀ L₁ 1 hC)
    (OrbitSurface.projection L₀.group '' K) hK a E
  rw [hImg] at h
  have changeGroup (Δ Δ' : Subgroup SL(2,ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
      [DiscreteTopology Δ'] [IsCancelSMul Δ' ℍ] (he : Δ = Δ') (U : Set ℍ) :
      HasOpeningCutoff Δ (OrbitSurface.projection Δ '' U) a E ↔
        HasOpeningCutoff Δ' (OrbitSurface.projection Δ' '' U) a E := by
    subst Δ'
    rfl
  rw [←hD]
  exact (changeGroup _ _ (cutLift_group Gamma l₀ F₀ z) K).symm.trans
    (h.symm.trans (changeGroup _ _ (cutLift_group Gamma l₁ F₁ z) K))

variable (B : BorderedGeometry.{u,v}) (hc : B.surface.domain = univ)
  (l : SL2Lift (sourceDeck B.surface))
local instance : DiscreteTopology l.group := source_lift_discrete B.surface l
local instance : IsCancelSMul l.group ℍ := source_lift_free B.surface l
variable {r : ℕ} {W : ℝ} (σ : Window B r W)

private theorem native_ordered_cut_open_eq_source (z : ℍ) :
    z ∈ cutOpen l.group (MarkedCut.orderedCut l.group (nativeTuple B hc l σ)) ↔
      ∀ i, B.surface.project z ∉ B.curves.trace (σ.val i) := by
  classical
  have hTrace (i : Fin r) : OrbitSurface.projection l.group z ∈
      Classes.trace l.group (nativeTuple B hc l σ i) ↔ B.surface.project z ∈ B.curves.trace (σ.val i) := by
    rw [← primitiveEquiv_trace B.surface hc B.curves l (σ.val i),
      ← sourceIsometry_projection B.surface hc l z]
    exact ((sourceIsometry B.surface hc l).injective.mem_set_image).symm
  constructor
  · intro hz i hi
    apply hz
    exact ⟨_,Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩,(hTrace i).mpr hi⟩
  · intro hz h
    obtain ⟨γ,hγ,ht⟩ := h
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hγ
    exact hz i ((hTrace i).mp ht)

/-- The original same window cuts out literally the same upstairs set,
independently of the selected real lift. -/
theorem native_ordered_cut_open_eq_of_lifts (l' : SL2Lift (sourceDeck B.surface)) :
    cutOpen l.group (MarkedCut.orderedCut l.group (nativeTuple B hc l σ)) =
      cutOpen l'.group (MarkedCut.orderedCut l'.group (nativeTuple B hc l' σ)) := by
  ext z
  exact (native_ordered_cut_open_eq_source B hc l σ z).trans
    (native_ordered_cut_open_eq_source B hc l' σ z).symm

/-- The common original chamber has equal physical area in either
coherent presentation of the same parent. -/
theorem native_ordered_chamber_area_eq_of_lifts (l' : SL2Lift (sourceDeck B.surface)) (z : ℍ) :
    let _ := source_lift_discrete B.surface l'
    let _ := source_lift_free B.surface l'
    (OrbitSurface.area l.group).real
        (ambientComponentImage l.group (MarkedCut.orderedCut l.group (nativeTuple B hc l σ)) z) =
      (OrbitSurface.area l'.group).real
        (ambientComponentImage l'.group (MarkedCut.orderedCut l'.group (nativeTuple B hc l' σ)) z) := by
  dsimp only
  let _ := source_lift_discrete B.surface l'
  let _ := source_lift_free B.surface l'
  let I := cutComponent l.group (MarkedCut.orderedCut l.group (nativeTuple B hc l σ)) z
  let I' := cutComponent l'.group (MarkedCut.orderedCut l'.group (nativeTuple B hc l' σ)) z
  have hI : I = I' := congrArg (fun U => connectedComponentIn U z)
    (native_ordered_cut_open_eq_of_lifts B hc l σ l')
  have hex (L : SL2Lift (sourceDeck B.surface)) {U : Set ℍ} (hU : IsOpen U) :
      let _ := source_lift_discrete B.surface L
      let _ := source_lift_free B.surface L
      (OrbitSurface.area L.group).real (OrbitSurface.projection L.group '' U) =
        B.surface.area.real (B.surface.project '' U) := by
    dsimp only
    let _ := source_lift_discrete B.surface L
    let _ := source_lift_free B.surface L
    let f := sourceIsometry B.surface hc L
    have hp : B.surface.project '' U = f '' (OrbitSurface.projection L.group '' U) := by
      rw [image_image]
      rfl
    have hU' : IsOpen (B.surface.project '' U) := by
      rw [hp]
      exact f.toHomeomorph.isOpenMap _ ((OrbitSurface.isOpenQuotientMap_projection L.group).isOpenMap U hU)
    have he := (sourceIsometry_area B.surface hc L).measure_preimage hU'.measurableSet.nullMeasurableSet
    rw [hp,f.injective.preimage_image,←hp] at he
    exact congrArg ENNReal.toReal he
  change (OrbitSurface.area l.group).real (OrbitSurface.projection l.group '' I) =
    (OrbitSurface.area l'.group).real (OrbitSurface.projection l'.group '' I')
  rw [←hI]
  have hIs : IsOpen I := cutComponent_open l.group _ z
  exact (hex l hIs).trans (hex l' hIs).symm

/-- Pairwise disjoint original native chambers remain disjoint when
their primitive windows are read in the coherent lift used by the spectrum. -/
theorem native_ordered_chambers_disjoint_of_lifts
    (l' : SL2Lift (sourceDeck B.surface)) {J : Type*} (τ : J → Window B r W) (z : J → ℍ)
    (hDis : Pairwise fun i j => Disjoint
      (ambientComponentImage l.group (MarkedCut.orderedCut l.group (nativeTuple B hc l (τ i))) (z i))
      (ambientComponentImage l.group (MarkedCut.orderedCut l.group (nativeTuple B hc l (τ j))) (z j))) :
    Pairwise fun i j => Disjoint
      (ambientComponentImage l'.group (MarkedCut.orderedCut l'.group (nativeTuple B hc l' (τ i))) (z i))
      (ambientComponentImage l'.group (MarkedCut.orderedCut l'.group (nativeTuple B hc l' (τ j))) (z j)) := by
  let _ := source_lift_discrete B.surface l'
  let f := sourceIsometry B.surface hc l
  let f' := sourceIsometry B.surface hc l'
  have hImg (i : J) :
      f '' ambientComponentImage l.group (MarkedCut.orderedCut l.group (nativeTuple B hc l (τ i))) (z i) =
        f' '' ambientComponentImage l'.group (MarkedCut.orderedCut l'.group
          (nativeTuple B hc l' (τ i))) (z i) := by
    rw [ambientComponentImage,ambientComponentImage,image_image,image_image]
    change B.surface.project '' cutComponent l.group _ (z i) =
      B.surface.project '' cutComponent l'.group _ (z i)
    rw [identical_component_of_identical_cut_open
      (sourceGroup B.surface ⟨WP.V5.Stage1.CollarLifted.actual_sourceDeck_discrete B.surface,
        WP.V5.Stage1.CollarLifted.actual_sourceDeck_torsionFree B.surface⟩) l l' _ _ (z i)
      (native_ordered_cut_open_eq_of_lifts B hc l (τ i) l')]
  intro i j hij
  apply (Set.disjoint_image_iff f'.injective).mp
  rw [←hImg i,←hImg j]
  exact (Set.disjoint_image_iff f.injective).mpr (hDis hij)

end WP.V5.CuspOpening
