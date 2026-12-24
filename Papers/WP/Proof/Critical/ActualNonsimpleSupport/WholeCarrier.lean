import Papers.WP.Proof.Local.ActualFillingAreaCap.Single
import Papers.WP.Proof.Critical.ActualNonsimpleSupport.Normalization
import Papers.WP.Proof.Local.PhysicalPairCut.Images
import Papers.WP.Proof.Geometry.OriginalMarkedCut.Profiles
import Papers.WP.Proof.Spectral.Huang.ActualNonsimpleSecondPartition.Partition
import Papers.WP.Proof.Geometry.CoherentSL.SourceWithLift

/-! The exact whole-carrier threshold in the original normalized carrier definition. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w
open Set
open scoped Classical ENNReal BigOperators UpperHalfPlane MatrixGroups

namespace WP.V5.Stage1.NonsimpleArea
open WP WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortFullFillingGeometry
open WP.External.ShortIntrinsicRegionGeometry WP.External.ShortIntrinsicBoundaryGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Stage1.CoherentLift
open WP.V5.Stage1.OriginalMarkedCut WP.V5.Stage1.TrueCutRecording
open WP.V5.Stage1.CarrierSourceExistence WP.V5.NSSecond WP.V5.CutFillingPrimitive
open WP.V5.Stage1.PhysicalPairCut
open WP.V5.BoundedCodes WP.V5.CarrierRootedCut WP.V5.CutFullSupport WP.V5.CutComponentFamily
open WP.Geometry.HyperbolicCusps

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G}
  (A : AmbientRealization H) (hcA : CompleteAmbient A)
  {SB : SourceBundle A hcA} (W0 : ClassicalWPSource SB)
  {g n : ℕ} (X : G.Moduli g n (fun _ => 0))
  (β : Fin n ≃ ParabolicCuspClass (chosenAmbientWPLift W0 g n X).group)
  (q : StarRecord (A.model g n X) (hcA g n X) (chosenAmbientWPLift W0 g n X) β)

include W0 in
/-- If an actual normalized carrier has no stable complementary component,
its original cut has only the carrier component. Its Euler complexity
equals that of the ambient surface and its filling geodesic has the exact
whole-surface lower bound. -/
theorem actual_no_stable_complement_carrier
    (hst : Stable g n)
    (α : (recordPiece (A.model g n X) (hcA g n X) (chosenAmbientWPLift W0 g n X)
      q.catalogue q.simple q.disjoint β q.root).model.curves.Primitive)
    (hFill : FullFilling _ (recordPiece (A.model g n X) (hcA g n X)
      (chosenAmbientWPLift W0 g n X) q.catalogue q.simple q.disjoint β q.root).boundary α) :
    let B := A.model g n X
    let l := chosenAmbientWPLift W0 g n X
    let D := recordDescriptor B (hcA g n X) l q.catalogue q.simple q.disjoint β
    let Q := recordPiece B (hcA g n X) l q.catalogue q.simple q.disjoint β q.root
    (¬ ∃ c : Fin D.components, c ≠ q.root ∧ Stable (D.genus c) (D.boundaryCount c)) →
      Q.model.negativeEuler = 2*g+n-2 ∧
        Real.pi * ((g : ℝ)-1+(n : ℝ)/2) ≤ B.curves.length (Q.primitiveProjection α) := by
  intro B l D Q hNo
  let b := hcA g n X
  let κ := nativeEdges B b l q.catalogue
  let hi := nativeEdges_injective B b l q.catalogue
  let hs := nativeEdges_simple B b l q.catalogue q.simple
  let hd := nativeEdges_disjoint B b l q.catalogue q.disjoint
  have hStable : ∀ c, Stable (D.genus c) (D.boundaryCount c) := cut_stable B b l κ hi hs hd β
  have hFinite : (Finset.univ : Finset (Fin D.components)) = {q.root} := by
    ext c
    simp only [Finset.mem_univ,Finset.mem_singleton,true_iff]
    by_contra hn
    exact hNo ⟨c,hn,hStable c⟩
  have hOne : D.components = 1 := by
    simpa only [Finset.card_univ,Fintype.card_fin,Finset.card_singleton] using congrArg Finset.card hFinite
  have hArea : B.surface.area univ = Q.model.surface.area univ :=
    (WP.V5.FillingAreaCap.single_component_area B b l β q hOne).symm
  have hEuler := B.euler_eq
  change B.negativeEuler + 2 = 2*B.genus + B.cusps + B.boundaries at hEuler
  rw [(A.topology g n X).1,(A.topology g n X).2,A.cusped g n X,Nat.add_zero] at hEuler
  have hEuler' : (B.negativeEuler : ℝ)+2=2*(g:ℝ)+(n:ℝ) := by exact_mod_cast hEuler
  have hEulerEq : Q.model.negativeEuler = B.negativeEuler := by
    have hr := congrArg ENNReal.toReal hArea
    rw [B.gauss_bonnet,Q.model.gauss_bonnet,ENNReal.toReal_ofReal (by positivity),
      ENNReal.toReal_ofReal (by positivity)] at hr
    exact_mod_cast (show (Q.model.negativeEuler : ℝ) = (B.negativeEuler : ℝ) by
      nlinarith only [hr,Real.pi_pos])
  have hCap := WP.V5.FillingAreaCap.record_fullFilling_complexity_le W0 B b (SB.regularity g n hst X)
    l β q α hFill
  change (Q.model.negativeEuler : ℝ) ≤ 2*Q.model.curves.length α/Real.pi at hCap
  rw [hEulerEq,← Q.length_preserved α] at hCap
  constructor
  · omega
  · have hh := (le_div_iff₀ Real.pi_pos).mp hCap
    have he := congrArg (fun t : ℝ => Real.pi*t) hEuler'
    nlinarith only [hh,he]

include W0 in
/-- Every original nonsimple primitive has its actual minimal carrier record.
The filling primitive on that record gives the no-stable-complement
threshold on the very same original primitive. -/
theorem exists_actual_nonsimple_record_whole_carrier_threshold
    (hst : Stable g n) (γ : (A.model g n X).curves.Primitive)
    (hns : ¬ SimpleTrace (A.model g n X) γ) :
    let B := A.model g n X
    let l := chosenAmbientWPLift W0 g n X
    ∃ q : StarRecord B (hcA g n X) l β,
      let D := recordDescriptor B (hcA g n X) l q.catalogue q.simple q.disjoint β
      let Q := recordPiece B (hcA g n X) l q.catalogue q.simple q.disjoint β q.root
      MinimalCarrierImage B γ (Q.point '' intrinsicInterior Q.model) ∧
        ((¬ ∃ c : Fin D.components, c ≠ q.root ∧ Stable (D.genus c) (D.boundaryCount c)) →
          Q.model.negativeEuler = 2*g+n-2 ∧
            Real.pi * ((g : ℝ)-1+(n : ℝ)/2) ≤ B.curves.length γ) := by
  intro B l
  let b := hcA g n X
  have hReg := SB.regularity g n hst X
  obtain ⟨SP,c,r,hReal,hRecord,_hGeom,_hWeight⟩ :=
    exists_actual_weighted_record_pair_partition W0 B b hReg l β
  let ζ : {gamma : B.curves.Primitive // ¬ SimpleTrace B gamma} := ⟨γ,hns⟩
  let q := r ζ
  let Q := recordPiece B b l q.catalogue q.simple q.disjoint β q.root
  obtain ⟨Z,_,_,hZ,hMin⟩ := hReal ζ
  have hQ : Q.point '' intrinsicInterior Q.model = (c ζ).val := (hRecord ζ).1
  have hQMin : MinimalCarrierImage B γ (Q.point '' intrinsicInterior Q.model) :=
    (hZ.trans hQ.symm) ▸ hMin
  obtain ⟨α,hProj⟩ := Q.lift_interior γ hQMin.1
  have hFill : FullFilling Q.model Q.boundary α :=
    (record_fullFilling_iff_minimum W0 B b hReg l β q α).mpr
      ⟨hProj.symm ▸ hns,hProj.symm ▸ hQMin⟩
  refine ⟨q,hQMin,?_⟩
  intro hNo
  have ht := actual_no_stable_complement_carrier A hcA W0 X β q hst α hFill hNo
  rw [hProj] at ht
  exact ht

include W0 in
/-- The normalized physical carrier has its actual formal-slot perimeter
and the sharp complexity lower length bound. Its genuine minimum record
identifies the whole-carrier branch and the proper exterior branch on the
same original image. -/
theorem original_nonsimple_carrier_geometry
    (hst : Stable g n) (γ : (A.model g n X).curves.Primitive)
    (hns : ¬ SimpleTrace (A.model g n X) γ) :
    let B := A.model g n X
    let l := chosenAmbientWPLift W0 g n X
    ∃ (Y : SingleCurvePieceData B γ) (q : StarRecord B (hcA g n X) l β),
      let D := recordDescriptor B (hcA g n X) l q.catalogue q.simple q.disjoint β
      let Q := recordPiece B (hcA g n X) l q.catalogue q.simple q.disjoint β q.root
      let m := Y.piece.model.negativeEuler
      Y.piece.point '' intrinsicInterior Y.piece.model = Q.point '' intrinsicInterior Q.model ∧
      MinimalCarrierImage B γ (Y.piece.point '' intrinsicInterior Y.piece.model) ∧
      1 ≤ m ∧ m = 2*Y.piece.model.genus + Y.piece.model.cusps + Y.piece.model.boundaries-2 ∧
      boundaryLength Y.piece.boundary ≤ 2*B.curves.length γ ∧
      Real.pi * (m:ℝ)/2 ≤ B.curves.length γ ∧
      ((∃ c : Fin D.components, c ≠ q.root ∧ Stable (D.genus c) (D.boundaryCount c)) →
        1 ≤ Y.piece.model.boundaries) ∧
      ((¬ ∃ c : Fin D.components, c ≠ q.root ∧ Stable (D.genus c) (D.boundaryCount c)) →
        m = 2*g+n-2 ∧ Real.pi*((g:ℝ)-1+(n:ℝ)/2) ≤ B.curves.length γ) := by
  intro B l
  let b := hcA g n X
  obtain ⟨Y,hYR,hYB,hMin,_⟩ := exists_single_curve_piece_fullFilling B b γ hns
  obtain ⟨q,hQMin,hThreshold⟩ := exists_actual_nonsimple_record_whole_carrier_threshold
    A hcA W0 X β hst γ hns
  let κ := nativeEdges B b l q.catalogue
  let hi := nativeEdges_injective B b l q.catalogue
  let hs := nativeEdges_simple B b l q.catalogue q.simple
  let hd := nativeEdges_disjoint B b l q.catalogue q.disjoint
  let D := recordDescriptor B b l q.catalogue q.simple q.disjoint β
  let Q := recordPiece B b l q.catalogue q.simple q.disjoint β q.root
  have hQR : IntrinsicRegionData B Q := pieceAt_region B b l κ hi hs hd β q.root
  have hQB : IntrinsicBoundaryData B Q := pieceAt_boundaryData B b l κ hi hs hd β q.root
  have hYMin : MinimalCarrierImage B γ (Y.piece.point '' intrinsicInterior Y.piece.model) := by
    refine ⟨Y.contains,?_⟩
    intro E ER EB hc
    apply hMin E ER EB
    intro δ hδ
    obtain rfl := Finset.mem_singleton.mp hδ
    exact hc
  have hImage := minimal_carrier_image_unique B γ Y.piece Q hYR hYB hQR hQB hYMin hQMin
  obtain ⟨hm,hm',_,hlen,_⟩ := single_curve_piece_normalization B γ Y
  refine ⟨Y,q,hImage,hYMin,hm,hm',Y.boundary_length_le,hlen,?_,?_⟩
  · rintro ⟨c,hc,_⟩
    have hc' : c ≠ q.root := hc
    have hdj := WP.V5.Stage1.NonzeroCommonCut.distinct_actual_child_images_disjoint B b l β κ hi hs hd c q.root hc'
    obtain ⟨x,hx⟩ := childImage_nonempty B b l β κ hi hs hd c
    have hproper : Y.piece.point '' intrinsicInterior Y.piece.model ≠ univ := by
      intro he
      have hQ := hImage.symm.trans he
      have hQMem : x ∈ Q.point '' intrinsicInterior Q.model := hQ.symm ▸ Set.mem_univ x
      exact Set.disjoint_left.mp hdj hx hQMem
    have hsurj : Function.Surjective B.surface.project := by
      intro p
      obtain ⟨z,_,he⟩ := B.surface.surjective_on_domain p
      exact ⟨z,he⟩
    have hconn : IsPreconnected (univ : Set B.surface.Point) := by
      rw [← hsurj.range_eq]
      exact isPreconnected_range (B.surface.continuous_project b)
    let : PreconnectedSpace B.surface.Point := preconnectedSpace_iff_univ.mpr hconn
    have hne : (Y.piece.point '' intrinsicInterior Y.piece.model).Nonempty := by
      obtain ⟨p,hp⟩ := WP.Critical.ShortConfiguration.primitive_trace_nonempty B γ
      exact ⟨p,Y.contains hp⟩
    by_contra! hzero
    have hz : Y.piece.model.boundaries = 0 := by omega
    have hf : frontier (Y.piece.point '' intrinsicInterior Y.piece.model) = ∅ := by
      rw [hYR.frontier_image]
      ext p
      simp [hz]
    exact hproper ((isClopen_iff_frontier_eq_empty.mpr hf).eq_univ hne)
  · intro hNo
    have he : Y.piece.model.surface.area univ = Q.model.surface.area univ := by
      rw [← hYR.area_image,← hQR.area_image,hImage]
    rw [Y.piece.model.gauss_bonnet,Q.model.gauss_bonnet] at he
    have hreal := (ENNReal.ofReal_eq_ofReal_iff (by positivity) (by positivity)).mp he
    have hp : (Y.piece.model.negativeEuler : ℝ) = (Q.model.negativeEuler : ℝ) := by
      nlinarith only [hreal,Real.pi_pos]
    have hp' : Y.piece.model.negativeEuler = Q.model.negativeEuler := by exact_mod_cast hp
    rw [hp']
    exact hThreshold hNo

end WP.V5.Stage1.NonsimpleArea
