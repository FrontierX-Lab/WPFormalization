import Papers.WP.Proof.Local.MarkedReference.ActualReferencePantsGenus
import Papers.WP.Proof.Topology.ActualMarkedCutFiberStability
import Papers.WP.Proof.Local.GenuineCutModuli.ActualChamberPantsInterior
import Papers.WP.Proof.Local.GenuineCutModuli.OriginalDescriptorLabels
import Papers.WP.Proof.Local.GenuineCutModuli.OriginalNativeMarkedChamberComparison
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualSingleCuffPresentation
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualSimpleCuffSides

/-! The native trivalent cut itself is an original reference pants system,
with the topology and deck presentation of each actual cuff. -/

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1250000

open Set Function
open scoped UpperHalfPlane MatrixGroups BigOperators

namespace WP.V5.GenuineChildCut

open WP WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.Statements
open WP.V5.Local.CoreSL WP.V5.Local.CutTree WP.V5.Local.BorderedSource WP.V5.BoundaryRelabelProposal
open WP.V5.Spectral.ActualCuspCountProof WP.V5.Stage1.DisjointCarriers
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut.MarkedCut FiniteCut.GlobalFactory

variable (R : CofiniteSurfaceGroup) (l : SL2Lift (Deck R.val)) [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
  {g n : ℕ} (P : PeripheralSystem R.val n)
  (hf : OrbitSurface.area l.group univ ≠ ⊤)
  (a : Fin (pantsDimension g n) → PSLAxis R.val) (ha : IsSimpleCut R.val a)

local notation "κ" => prescribedNativeTuple R.val l a
local notation "hκ" => prescribedNativeTuple_simple_disjoint R.val l a ha
local notation "β" => peripheralCuspClassEquiv R.val l P
local notation "D" => cutData l.group κ (hκ).1 (hκ).2.1 (hκ).2.2 hf β
local notation "F" => orderedCut l.group κ
local notation "hS" => orderedCut_simple l.group κ (hκ).2.1
local notation "hD" => orderedCut_disjoint l.group κ (hκ).2.2
local notation "V" => FiniteCut.MarkedCut.componentEquiv l.group κ (hκ).1 (hκ).2.1 (hκ).2.2 hf β

private theorem cut_vertex_has_original_halfside
    (e : Fin (pantsDimension g n)) (v : Fin (D).components) :
    ∃ s : Fin (pantsDimension g n) × Fin 2, (D).edgeVertex s = v := by
  have hc := cut_connected l.group κ (hκ).1 (hκ).2.1 (hκ).2.2 hf β
  have h := hc.2 ((D).edgeVertex (e,0)) (Finset.mem_univ _) v (Finset.mem_univ _)
  induction h with
  | refl => exact ⟨(e,0),rfl⟩
  | @tail x y _ hy _ =>
    obtain ⟨_,_,i,h | h⟩ := hy
    · exact ⟨(i,1),h.2⟩
    · exact ⟨(i,0),h.2⟩

private theorem native_trivalent_cut_chamber_topology
    (e : Fin (pantsDimension g n)) (c : Fin (D).components)
    (hc : (D).genus c = 0 ∧ (D).boundaryCount c = 3) :
    Nonempty (componentImage l.group F ((V).symm c) ≃ₜ PantsInterior) := by
  let v := (V).symm c
  let z := FiniteCut.GlobalFactory.lift l.group F v
  let hz := FiniteCut.GlobalFactory.lift_mem l.group F v
  obtain ⟨s,hs⟩ := cut_vertex_has_original_halfside R l P hf a ha e c
  let C := nativeMarkedPhysicalHalfSideEquiv l.group κ (hκ).1 (hκ).2.1 (hκ).2.2 hf β c
  let j := C.symm ⟨s,hs⟩
  have hCount := (boundaryCount_eq_model l.group κ (hκ).1 (hκ).2.1 (hκ).2.2 hf β c).symm.trans hc.2
  change Nonempty (FiniteCut.ambientComponentImage l.group F z ≃ₜ PantsInterior)
  exact actual_chamber_pants_interior l.group F z hz hf hS hD hc.1 hCount j

private def nativePantsComplementHomeomorph :
    complement l.group F ≃ₜ SurfaceCutPoint a := by
  let E := originalNativeCutDownstairsHomeomorph R.val l a
  have h : (downstairsCut R.val a)ᶜ = surfaceCutComplement a := by
    ext p
    simp only [downstairsCut,mem_compl_iff,mem_iUnion,not_exists,surfaceCutComplement,mem_ofPred_eq]
    rfl
  exact E.trans (Homeomorph.setCongr h)

/-- The actual graph, without a chosen pants system on the parent, constructs
a reference of its stable type as soon as one of its labelled cuffs is present. -/
theorem exists_original_reference_pants_of_nonempty_trivalent_cut
    (hStableType : Stable g n) (i : Fin (pantsDimension g n))
    (hPants : ∀ c, (D).genus c = 0 ∧ (D).boundaryCount c = 3) :
    ∃ P' : ReferencePants R P g, P'.axis = a := by
  classical
  let E := nativePantsComplementHomeomorph R l a
  let C := WP.V5.Local.CoreSL.componentEquiv E
  have hTopo (v : SurfaceCutComponent a) :
      Nonempty (SurfaceComponentPoints a v ≃ₜ PantsInterior) := by
    let w := C.symm v
    let c := (V) w
    obtain ⟨H₀⟩ := native_trivalent_cut_chamber_topology R l P hf a ha i c (hPants c)
    rw [show (V).symm c = w from (V).symm_apply_apply w] at H₀
    let J : {q : complement l.group F // ConnectedComponents.mk q = w} ≃ₜ SurfaceComponentPoints a v :=
      E.subtype (fun q => by
        rw [←componentEquiv_mk,C.eq_symm_apply])
    let L : componentImage l.group F w ≃ₜ
        {q : complement l.group F // ConnectedComponents.mk q = w} :=
      { toFun := fun p =>
          let q : complement l.group F := ⟨p.val,ambient_image_subset l.group F (FiniteCut.GlobalFactory.lift l.group F w) p.property⟩
          ⟨q,(componentImage_iff l.group F w q).mp p.property⟩
        invFun := fun q => ⟨q.val.val,(componentImage_iff l.group F w q.val).mpr q.property⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        continuous_toFun := (continuous_subtype_val.subtype_mk _).subtype_mk _
        continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _ }
    exact ⟨J.symm.trans (L.symm.trans H₀)⟩
  have hNum : (D).components = 2*g+n-2 := by
    have hTotal := (D).sum_boundaryCount
    have hThree (c : Fin (D).components) : (D).boundaryCount c = 3 := (hPants c).2
    simp only [hThree,Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul] at hTotal
    have hStable := hStableType
    unfold Stable pantsDimension at *
    omega
  let sides (i : Fin (pantsDimension g n)) : CutSides (a i) :=
    Classical.choice (actual_simple_psl_cuff_sides R.val (a i) (ha.1 i))
  exact ⟨{
    stable := hStableType
    axis := a
    simple := ha.1
    disjoint := ha.2
    componentCount := C.symm.trans ((V).trans (finCongr hNum))
    componentTopology := hTopo
    sides := sides
    presentation := fun i => actual_single_cuff_has_presentation R.val (a i) (sides i) (ha.1 i)
  }, rfl⟩

/-- The specified trivalent actual native cut supplies a genuine
reference pants system on its same original complete surface. -/
theorem exists_original_reference_pants_of_trivalent_cut
    (stock : ReferencePants R P g)
    (hPants : ∀ c, (D).genus c = 0 ∧ (D).boundaryCount c = 3) :
    ∃ P' : ReferencePants R P g, P'.axis = a := by
  classical
  by_cases h : Nonempty (Fin (pantsDimension g n))
  · obtain ⟨i⟩ := h
    exact exists_original_reference_pants_of_nonempty_trivalent_cut
      R l P hf a ha stock.stable i hPants
  · exact ⟨stock,funext fun i => (h ⟨i⟩).elim⟩

end WP.V5.GenuineChildCut
