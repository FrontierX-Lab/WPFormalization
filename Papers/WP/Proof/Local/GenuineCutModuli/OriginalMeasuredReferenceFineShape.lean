import Papers.WP.Proof.Local.GenuineCutModuli.NativeMeasuredGraphAMove
import Papers.WP.Proof.Local.GenuineCutModuli.PantsGraphFramedRegluing
import Papers.WP.Proof.Local.GenuineCutModuli.FineCutCuffReindex

/-! Choose an actual measured parent chart with any prescribed full pants
refinement, retaining the geometric order of its marked physical cuffs. -/

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

open Set Function MeasureTheory
open scoped UpperHalfPlane MatrixGroups BigOperators

namespace WP.V5.GenuineChildCut

open WP WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.V5.Local.BorderedSource WP.V5.Local.Joint WP.V5.Local.Statements WP.V5.Local.MarkedReference
open WP.V5.BoundaryRelabelProposal WP.V5.Spectral.ActualCuspCountProof
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut FiniteCut.MarkedCut
open WP.Geometry.HyperbolicCusps

private def fineIsomorphism_of_framed_incidence {n r : ℕ} {V : Type*}
    (A B : MulticurveCutData n r)
    (u : Fin A.components ≃ V) (v : Fin B.components ≃ V)
    (s : Fin r → Bool) (q : Slot n r ≃ Slot n r)
    (e : Fin r ≃ Fin r) (f : Fin r → Bool)
    (hA : ∀ c, A.genus c = 0) (hB : ∀ c, B.genus c = 0)
    (hCusp : ∀ i : Fin n, q (.inl i) = .inl i)
    (hSide : ∀ i j, q (.inr (i,j)) = .inr (e i,if f i then j.rev else j))
    (h : reorientPantsIncidence (u ∘ multicurveIncidence A) s =
      v ∘ multicurveIncidence B ∘ q) :
    A.Isomorphism (B.reindexFineCuffs e) := by
  refine ⟨u.trans v.symm,fun i => s i != f i,?_,?_,?_⟩
  · intro c
    exact (hB _).trans (hA c).symm
  · intro i
    have hi := congrFun h (.inl i)
    simp only [reorientPantsIncidence_eq_comp,Function.comp_apply,hCusp] at hi
    change u (A.cuspVertex i) = v (B.cuspVertex i) at hi
    exact (v.symm_apply_eq).mpr hi
  · intro i j
    have hi := congrFun h (.inr (i,if s i then j.rev else j))
    simp only [Function.comp_apply,hSide] at hi
    let k := if s i then j.rev else j
    change u (A.edgeVertex (i,if s i then k.rev else k)) =
      v (B.edgeVertex (e i,if f i then k.rev else k)) at hi
    apply v.injective
    change v (v.symm (u (A.edgeVertex (i,j)))) =
      v (B.edgeVertex (e i,if s i != f i then j.rev else j))
    rw [v.apply_symm_apply]
    cases hs : s i <;> cases hf : f i <;> simpa [k,hs,hf] using hi

universe u v w
variable {Ψ : PsiTheory} {G : WeilPeterssonGeometry.{u, v} Ψ}
  {H : HyperbolicCurveGeometry.{u, v, w} G} {A : AmbientRealization H}
  {hc : CompleteAmbient A} {SB : SourceBundle A hc}
  (W : ClassicalWPSource SB) (J : ClassicalBorderedSlices W)
  {g n : ℕ} (hg : Stable g n)

local notation "S" => W.typeData g n hg
local notation "R" => (S).reference
local notation "P" => (S).referencePeripheral
local notation "p" => pantsDimension g n
local notation "native" l:max D:max => originalReferencePantsNativeDescriptor l D
local notation "Base" => (S).pants

set_option maxHeartbeats 1000000 in
-- The original A-move and physical marking chains retain all dependent chart equalities.
include J in
/-- Realize the given full pants shape on the actual original marked
coordinate measure, with the exact cuff permutation for the refinement. -/
theorem exists_original_measured_reference_of_fine_shape
    (l : SL2Lift (Deck (R).val)) [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
    (D : MulticurveCutData n p) (hD : D.ConnectedWithin Finset.univ)
    (hDPants : ∀ c, D.genus c = 0 ∧ D.boundaryCount c = 3)
    (hEuler : (∑ c, D.genus c) + p + 1 = g + D.components) :
    ∃ (E : ReferencePants (R) P g) (C : MeasurablePhysicalFNCoordinates E (fun _ => 0))
      (e : Fin p ≃ Fin p),
      Nonempty ((native l E).Isomorphism (D.reindexFineCuffs e)) ∧
      C.measure.map ((J.typeSource g n hg).family.zero.marked) = markedFNMeasure (S).fn := by
  let AC := actualReferencePantsCut (R) l P (Base)
  let hf := actual_reference_native_finite_area (R) l
  let β := peripheralCuspClassEquiv (R).val l P
  have hConn : (native l Base).ConnectedWithin Finset.univ :=
    cut_connected l.group AC.classes AC.injective AC.simple AC.disjoint hf β
  have hPants (c : Fin (native l Base).components) :
      (native l Base).genus c = 0 ∧ (native l Base).boundaryCount c = 3 := by
    have hh := actual_pants_cut_boundaryCount_eq_three l.group AC.classes AC.injective AC.simple
      AC.disjoint hf β hg rfl AC.component_count AC.component_topology c
    exact ⟨hh.2,hh.1⟩
  have hBase : (∑ c, (native l Base).genus c) + p + 1 = g + (native l Base).components := by
    have hTotal := (native l Base).sum_boundaryCount
    simp only [fun c => (hPants c).2,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
      smul_eq_mul] at hTotal
    simp only [fun c => (hPants c).1,Finset.sum_const_zero,zero_add]
    have hStable := hg
    unfold Stable pantsDimension at *
    omega
  obtain ⟨v,q,e,f,hCusp,hHalf,hChain⟩ := exists_original_pants_graph_amoves_to_framed_descriptor
    (native l Base) D hConn hD hPants hDPants hBase hEuler
  obtain ⟨E,w,s,C,hs,hC⟩ := original_complete_measured_pants_graph_amoves W J hg l _ hChain
  let AE := actualReferencePantsCut (R) l P E
  have hE (c : Fin (native l E).components) : (native l E).genus c = 0 :=
    (actual_pants_cut_boundaryCount_eq_three l.group AE.classes AE.injective AE.simple AE.disjoint
      hf β hg rfl AE.component_count AE.component_topology c).2
  exact ⟨E,C,e,⟨fineIsomorphism_of_framed_incidence (native l E) D w v s q e f
    hE (fun c => (hDPants c).1) hCusp hHalf hs⟩,hC⟩

set_option maxHeartbeats 1000000 in
-- The original A-move and physical marking chains retain all dependent chart equalities.
include J in
/-- The same original framed pants reference carries the original marked
measure on every nonnegative physical boundary-length slice. -/
theorem exists_original_measured_reference_of_fine_shape_on_length_faces
    (l : SL2Lift (Deck (R).val)) [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
    (D : MulticurveCutData n p) (hD : D.ConnectedWithin Finset.univ)
    (hDPants : ∀ c, D.genus c = 0 ∧ D.boundaryCount c = 3)
    (hEuler : (∑ c, D.genus c) + p + 1 = g + D.components) :
    ∃ (E : ReferencePants R P g) (e : Fin p ≃ Fin p),
      Nonempty ((native l E).Isomorphism (D.reindexFineCuffs e)) ∧
      ∀ (L : Fin n → ℝ) (hL : ∀ i, 0 ≤ L i),
        ∃ C : MeasurablePhysicalFNCoordinates E L,
        C.measure = BorderedWP.markedFNMeasure ((J.typeSource g n hg).family.coordinates L hL) := by
  let AC := actualReferencePantsCut (R) l P (Base)
  let hf := actual_reference_native_finite_area (R) l
  let β := peripheralCuspClassEquiv (R).val l P
  have hConn : (native l Base).ConnectedWithin Finset.univ :=
    cut_connected l.group AC.classes AC.injective AC.simple AC.disjoint hf β
  have hPants (c : Fin (native l Base).components) :
      (native l Base).genus c = 0 ∧ (native l Base).boundaryCount c = 3 := by
    have hh := actual_pants_cut_boundaryCount_eq_three l.group AC.classes AC.injective AC.simple
      AC.disjoint hf β hg rfl AC.component_count AC.component_topology c
    exact ⟨hh.2,hh.1⟩
  have hBase : (∑ c, (native l Base).genus c) + p + 1 = g + (native l Base).components := by
    have hTotal := (native l Base).sum_boundaryCount
    simp only [fun c => (hPants c).2,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
      smul_eq_mul] at hTotal
    simp only [fun c => (hPants c).1,Finset.sum_const_zero,zero_add]
    have hStable := hg
    unfold Stable pantsDimension at *
    omega
  obtain ⟨v,q,e,f,hCusp,hHalf,hChain⟩ := exists_original_pants_graph_amoves_to_framed_descriptor
    (native l Base) D hConn hD hPants hDPants hBase hEuler
  have hStart : reorientPantsIncidence (Equiv.refl _ ∘ multicurveIncidence (native l Base))
      (fun _ => false) = multicurveIncidence (native l Base) := by
    funext x
    rcases x with x | ⟨e,j⟩ <;> rfl
  obtain ⟨E,w,s,hs,hTransfer⟩ := original_native_measured_pants_graph_amoves_with_frames
    W J hg l Base (Equiv.refl _) (fun _ => false) _ (hStart.symm ▸ hChain)
  let AE := actualReferencePantsCut (R) l P E
  have hE (c : Fin (native l E).components) : (native l E).genus c = 0 :=
    (actual_pants_cut_boundaryCount_eq_three l.group AE.classes AE.injective AE.simple AE.disjoint
      hf β hg rfl AE.component_count AE.component_topology c).2
  refine ⟨E,e,⟨fineIsomorphism_of_framed_incidence (native l E) D w v s q e f
    hE (fun c => (hDPants c).1) hCusp hHalf hs⟩,?_⟩
  intro L hL
  let C₀ := (J.typeSource g n hg).family.coordinates L hL
  obtain ⟨C,hC⟩ := hTransfer L (MeasurablePhysicalFNCoordinates.ofClassical C₀)
  exact ⟨C,hC.symm⟩

end WP.V5.GenuineChildCut
