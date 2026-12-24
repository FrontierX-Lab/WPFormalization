import Papers.WP.Proof.Local.GenuineCutModuli.ReferencePantsOfActualCut
import Papers.WP.Proof.Local.GenuineCutModuli.OriginalMarkedTransportedAxes
import Papers.WP.Proof.Local.GenuineCutModuli.OriginalCutDescriptorBetween
import Papers.WP.Proof.Local.WeilPetersson.ActualGeometricMarkingGroup
import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.OriginalCutFrickeRoot

/-! A geometric automorphism carries a full reference pants system to
its primitive geodesics on the same original surface. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

open Set
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.BoundaryRelabelProposal

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint
open WP.V5.Local.Statements WP.V5.Local.WPSource WP.V5.Local.CutTree
open WP.V5.Local.MarkedReference WP.V5.GenuineChildCut WP.V5.Stage1.DisjointCarriers
open WP.V5.Spectral.ActualCuspCountProof
open WP.Geometry.HyperbolicModel FiniteCut.MarkedCut WP.Geometry.HyperbolicCusps
open WP.Geometry.HyperbolicModel.Axial.Classification
open WP.V5.Local.BasedCarrier (IsAxial axial_ne_one)
open WP.V5.Local.CuspLabels (parabolic_not_axial)
open WP.V5.Local.ConformalWitness.ScreenedFiniteCap (parabolic_iff_not_axial_of_deck)

variable {R : CofiniteSurfaceGroup} {g n : ℕ} {P : PeripheralSystem R.val n}

private theorem geometric_marking_preserves_parabolic {f : MulAut (Deck R.val)}
    (hf : GeometricMarkingChange P f) (d : Deck R.val)
    (hd : IsParabolicPSL (d : PSL2)) : IsParabolicPSL (f d : PSL2) := by
  obtain ⟨j,c,k,hk,he⟩ := (P.complete d).mp hd
  obtain ⟨u,hu⟩ := hf.1 j
  refine (P.complete (f d)).mpr ⟨j,f c*u,k,hk,?_⟩
  rw [he,map_mul,map_mul,map_inv,map_zpow,hu,conj_zpow]
  group

set_option maxHeartbeats 1500000 in
-- Compare both dependent native descriptors before constructing the new reference.
/-- The geometric image of the original marked pants decomposition has
literal primitive deck words and is again a genuine pants decomposition. -/
theorem exists_actual_geometric_marking_pants_image
    (l : SL2Lift (Deck R.val)) [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
    (D : ReferencePants R P g) (f : MulAut (Deck R.val)) (hf : GeometricMarkingChange P f) :
    ∃ E : ReferencePants R P g, ∀ i, (E.axis i).deck = f (D.axis i).deck := by
  have hAx (i : Fin (pantsDimension g n)) : IsAxial (f (D.axis i).deck : PSL2) := by
    let a := D.axis i
    have ha : IsAxial (a.deck : PSL2) := ⟨a.axis,a.isometry,a.period,a.period_pos,a.translates⟩
    have hne : (f a.deck : PSL2) ≠ 1 := by
      intro h
      apply axial_ne_one ha
      exact congrArg (fun d : Deck R.val => (d : PSL2))
        (f.injective ((Subtype.ext h).trans f.map_one.symm))
    by_contra hn
    have hP := (parabolic_iff_not_axial_of_deck R.val _ (f a.deck).property hne).mpr hn
    have hPrev := geometric_marking_preserves_parabolic (geometricMarkingChange_inv P hf)
      (f a.deck) hP
    change IsParabolicPSL (f.symm (f a.deck) : PSL2) at hPrev
    rw [f.symm_apply_apply] at hPrev
    exact (parabolic_not_axial hPrev) ha
  obtain ⟨F,hF,hAct⟩ := hf.2
  let ha : IsSimpleCut R.val D.axis := ⟨D.simple,D.disjoint⟩
  obtain ⟨b,hWord,hb⟩ := exists_geometrically_transported_simple_axes
    R.val R.val D.axis ha f F hAct hAx
  let hArea := actual_reference_native_finite_area R l
  let β := peripheralCuspClassEquiv R.val l P
  have hCusp (j : Fin n) : ∃ (p q : primitiveParabolics l.group) (d : Deck R.val),
      β j = Quotient.mk (parabolicCuspSetoid l.group) p ∧
      β j = Quotient.mk (parabolicCuspSetoid l.group) q ∧
      IsParabolicPSL (l.equivalence p.val : PSL2) ∧
      f (l.equivalence p.val) = d*l.equivalence q.val*d⁻¹ := by
    obtain ⟨d,hd⟩ := hf.1 j
    let p := peripheralPrimitive R.val l P j
    refine ⟨p,p,d,rfl,rfl,?_,?_⟩
    · change IsParabolicPSL (l.equivalence (peripheralLift R.val l P j) : PSL2)
      rw [peripheralLift_project]
      exact P.parabolic j
    · change f (l.equivalence (peripheralLift R.val l P j)) =
        d*l.equivalence (peripheralLift R.val l P j)*d⁻¹
      simpa only [peripheralLift_project] using hd
  obtain ⟨I⟩ := nonempty_original_native_cut_isomorphism_of_marking R.val R.val D.axis b ha hb l l
    hArea hArea β β f hWord R.property.2 F hF hAct hCusp
  let C := actualReferencePantsCut R l P D
  have hOld := actual_pants_cut_boundaryCount_eq_three l.group C.classes
    C.injective C.simple C.disjoint hArea β D.stable rfl C.component_count C.component_topology
  obtain ⟨E,hE⟩ := exists_original_reference_pants_of_trivalent_cut R l P hArea b hb D (fun c => by
    let a := I.vertexEquiv.symm c
    have hA : I.vertexEquiv a = c := I.vertexEquiv.apply_symm_apply c
    have hB := I.boundaryCount_eq a
    have hG := I.genus_eq a
    rw [hA] at hB hG
    exact ⟨hG.trans (hOld a).2,hB.symm.trans (hOld a).1⟩)
  exact ⟨E,fun i => by rw [hE]; exact hWord i⟩

end WP.V5.BoundaryRelabelProposal
