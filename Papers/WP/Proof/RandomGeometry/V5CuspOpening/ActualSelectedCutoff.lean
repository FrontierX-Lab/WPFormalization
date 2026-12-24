import Papers.WP.Proof.RandomGeometry.V5CuspOpening.IntrinsicCapScreen
import Papers.WP.Proof.Geometry.CuspOpeningActualCutTransport
import Papers.WP.Proof.Geometry.OriginalMarkedCut.SourceBudgets

/-! An accepted screen supplies the literal cutoff on the true child
underlying the original P.3 marked count. Neither a new chosen physical
model nor a transport of a scalar spectral estimate is assumed. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set
open scoped UpperHalfPlane MatrixGroups ENNReal
universe u v w z

namespace WP.V5.DenseCapCount
open WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.Local.BorderedWP
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut WP.Geometry.HyperbolicCusps
open WP.V5.Stage1.TrueCutRecording WP.V5.Stage1.CoherentLift WP.V5.GenuineChildCut
open WP.V5.CuspOpening WP.V5.ActualCutFibre

section CutCoordinates

variable (B : BorderedGeometry.{u,v}) (hc : B.surface.domain = univ)
  (l : SL2Lift (sourceDeck B.surface))
local instance openingActualCut_discrete : DiscreteTopology l.group := source_lift_discrete B.surface l
local instance openingActualCut_free : IsCancelSMul l.group ℍ := source_lift_free B.surface l
variable {n r : ℕ} {W : ℝ} (β : Fin n ≃ ParabolicCuspClass l.group) (σ : Window B r W)

local notation "kappa" => nativeTuple B hc l σ
local notation "hI" => nativeTuple_injective B hc l σ
local notation "hS" => nativeTuple_simple B hc l σ
local notation "hD" => nativeTuple_disjoint B hc l σ
local notation "hf" => source_lift_finite_area B.surface hc l
local notation "F" => MarkedCut.orderedCut l.group kappa
local notation "E" => MarkedCut.componentEquiv l.group kappa hI hS hD hf β

/-- A point in the exact chamber from which the native selected child was
constructed. It identifies the chamber of P.2 with the child of P.3. -/
def nativeMarkedCutChildPoint (c : Fin (descriptor B hc l β σ).components) : ℍ :=
  GlobalFactory.lift l.group F ((E).symm c)

theorem native_marked_cut_child_point_mem (c : Fin (descriptor B hc l β σ).components) :
    nativeMarkedCutChildPoint B hc l β σ c ∈ cutOpen l.group F :=
  GlobalFactory.lift_mem l.group F ((E).symm c)

theorem has_opening_cutoff_on_marked_cut_child
    (hΓ : DeckRegularity B.surface) (c : Fin (descriptor B hc l β σ).components)
    (Lambda : SurfaceGroup) (C : CoreCoordinateRealization (piece B hc l β σ c).model.surface Lambda)
    (a e : ℝ≥0∞) (h : HasActualCoreOpeningCutoff Lambda a e) :
    let z := nativeMarkedCutChildPoint B hc l β σ c
    HasOpeningCutoff (pieceGroup l.group F z)
      (OrbitSurface.projection (pieceGroup l.group F z) '' pieceDomain l.group F z) a e := by
  let z := nativeMarkedCutChildPoint B hc l β σ c
  let S := (piece B hc l β σ c).model.surface
  let G := sourceGroup B.surface hΓ
  have hz := native_marked_cut_child_point_mem B hc l β σ c
  have hs := MarkedCut.orderedCut_simple l.group kappa hS
  have hd := MarkedCut.orderedCut_disjoint l.group kappa hD
  have hg : sourceDeck S = (cutSurface G l F z).val.group := by
    change sourceDeck (finiteCutQuotientSurface l.group hf F hs hd z hz) = _
    exact actual_sourceDeck G l F z hf hs hd hz
  have hK : S.domain = pieceDomain l.group F z := rfl
  exact has_opening_cutoff_of_actual_cut_coordinates G l F z S hg hK Lambda C a e h

/-- The spatial trial uses exactly the full Gauss--Bonnet cap area,
transported to the original open ambient chamber through its null boundary. -/
theorem native_marked_cut_child_area (c : Fin (descriptor B hc l β σ).components) :
    let z := nativeMarkedCutChildPoint B hc l β σ c
    (OrbitSurface.area l.group).real (ambientComponentImage l.group F z) =
      2*Real.pi*(2*((descriptor B hc l β σ).genus c:ℝ) +
        ((descriptor B hc l β σ).boundaryCount c:ℝ)-2) := by
  let z := nativeMarkedCutChildPoint B hc l β σ c
  let J := pieceGroup l.group F z
  let K := pieceDomain l.group F z
  have hz := native_marked_cut_child_point_mem B hc l β σ c
  have h := WP.V5.Stage1.OriginalMarkedCut.sourceArea_eq B hc l kappa hI hS hD β c
  let Q := MarkedCut.pieceAt l.group kappa hI hS hD hf β c
  have hLift := WP.V5.Stage1.IntrinsicULift.sourcePiece_model_area_image B hc l Q univ
  have hAll : ULift.up '' (univ : Set Q.model.surface.Point) =
      (univ : Set (ULift.{u} Q.model.surface.Point)) := by
    apply subset_antisymm (subset_univ _)
    intro q _
    exact ⟨q.down,mem_univ _,ULift.up_down q⟩
  rw [hAll] at hLift
  change (piece B hc l β σ c).model.surface.area univ = (ConvexDomain.canonicalArea J K) univ at hLift
  change ((piece B hc l β σ c).model.surface.area univ).toReal = _ at h
  rw [hLift] at h
  rw [ConvexDomain.canonicalArea_univ J K (pieceDomain_invariant l.group F z)
    (pieceDomain_closed l.group F z),pieceDomain_area_eq_interior l.group F z hz] at h
  change (OrbitSurface.area l.group (ambientComponentImage l.group F z)).toReal = _
  rw [←ambientMap_image_component,ambientMap_area_image l.group F z _
    (componentOrbitImage_open l.group F z).measurableSet subset_rfl]
  exact h

end CutCoordinates

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H} {hc : CompleteAmbient A}
  {SB : SourceBundle A hc} {W₀ : ClassicalWPSource SB} (Slices : ClassicalBorderedSlices W₀)
  (T : MulticurveTopology.{u,v,w,z} G H) {g n k : ℕ}
  (β : ∀ X : G.Moduli g n (fun _=>0), Fin n ≃
    ParabolicCuspClass (chosenSourceLift (A.model g n X).surface).group)
  (W : ℝ) (o : OriginalCapOrbit T (g:=g) (n:=n) (k:=k))

/-- For a given marked tuple counted by the same original P.3 summand,
acceptance yields the cutoff on the actual one-waist cut subgroup. -/
theorem actual_selected_child_has_opened_cutoff
    (F : OriginalCapChildFamily T (hc:=hc) W β o)
    (hF : PointwiseReindexedFamily A hc β (T.cut o.val) W W₀ Slices (T.cut_stable o.val) F)
    (p : ActualPoint A hc β (T.cut o.val) W) (a e : ℝ≥0∞)
    (h : F p (originalCapOrbitChild T o) ∉ physicalBadOpeningFibre Slices (T.cut o.val)
      (T.cut_stable o.val) (originalCapOrbitChild T o) (actualLengths A hc β (T.cut o.val) W p) a e) :
    let B := A.model g n p.1
    let l := chosenSourceLift B.surface
    let _ := chosenSourceLift_discrete B.surface
    let _ := chosenSourceLift_free B.surface
    let J := MarkedCut.orderedCut l.group (nativeTuple B (hc g n p.1) l p.2.val)
    ∃ I : MulticurveCutData.Isomorphism (actualDescriptor A hc β (T.cut o.val) W p) (T.cut o.val),
    let c := I.vertexEquiv.symm (originalCapOrbitChild T o)
    let z := nativeMarkedCutChildPoint B (hc g n p.1) l (β p.1) p.2.val c
    z ∈ cutOpen l.group J ∧
    HasOpeningCutoff (pieceGroup l.group J z)
      (OrbitSurface.projection (pieceGroup l.group J z) '' pieceDomain l.group J z) a e ∧
    (OrbitSurface.area l.group).real (ambientComponentImage l.group J z) = 2*Real.pi*((k:ℝ)-1) := by
  classical
  obtain ⟨I,hI⟩ := hF p
  let c := I.vertexEquiv.symm (originalCapOrbitChild T o)
  let D := T.cut o.val
  have hcI : I.vertexEquiv c = originalCapOrbitChild T o := I.vertexEquiv.apply_symm_apply _
  obtain ⟨rho,C,hρ,_⟩ := hI c
  refine ⟨I,?_⟩
  let t := decode A hc β D W W₀ Slices (T.cut_stable o.val) F p
  have hRep : representedBy W₀ Slices D (T.cut_stable o.val) t (I.vertexEquiv c) rho := hρ
  have hGood : t.2 (I.vertexEquiv c) ∉ physicalBadOpeningFibre Slices D (T.cut_stable o.val)
      (I.vertexEquiv c) t.1 a e := by
    have get (d : Fin D.components) (hd : d = originalCapOrbitChild T o) :
        t.2 d ∉ physicalBadOpeningFibre Slices D (T.cut_stable o.val) d t.1 a e := by
      subst d
      exact h
    exact get _ hcI
  have hCut : HasActualCoreOpeningCutoff (BorderedWP.markedImage rho) a e :=
    not_not.mp ((mem_physicalBadOpeningFibre_iff_of_representedBy Slices D (T.cut_stable o.val)
      t (I.vertexEquiv c) rho a e hRep).not.mp hGood)
  let B := A.model g n p.1
  let l := chosenSourceLift B.surface
  let hReg : DeckRegularity B.surface :=
    ⟨WP.V5.Stage1.CollarLifted.actual_sourceDeck_discrete B.surface,
      WP.V5.Stage1.CollarLifted.actual_sourceDeck_torsionFree B.surface⟩
  refine ⟨native_marked_cut_child_point_mem B (hc g n p.1) l (β p.1) p.2.val c,
    has_opening_cutoff_on_marked_cut_child B (hc g n p.1) l (β p.1) p.2.val hReg c _ C a e hCut,?_⟩
  have hArea := native_marked_cut_child_area B (hc g n p.1) l (β p.1) p.2.val c
  dsimp only at hArea
  have hGen : (actualDescriptor A hc β D W p).genus c = 0 := by
    rw [←I.genus_eq c,hcI,original_cap_orbit_child_genus]
  have hBounds : (actualDescriptor A hc β D W p).boundaryCount c = k+1 := by
    rw [I.boundaryCount_eq c,hcI,original_cap_orbit_child_boundary_count]
  rw [hArea]
  have hScalar : 2*((actualDescriptor A hc β D W p).genus c:ℝ) +
      ((actualDescriptor A hc β D W p).boundaryCount c:ℝ)-2 = (k:ℝ)-1 := by
    rw [hGen,hBounds]
    push_cast
    ring
  exact congrArg (fun y : ℝ => 2*Real.pi*y) hScalar

end WP.V5.DenseCapCount
