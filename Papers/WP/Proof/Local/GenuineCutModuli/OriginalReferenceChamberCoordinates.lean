import Papers.WP.Proof.Local.GenuineCutModuli.OriginalReferenceChamberWords
import Papers.WP.Proof.Local.GenuineCutModuli.OriginalChamberJointReadout
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.OriginalChamberSpectatorLengths

/-! Actual original joint marked readouts for every native reference
component. The external lengths use the exact ambient physical words. -/

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

open Set Function MeasureTheory
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.GenuineChildCut

open WP WP.External WP.External.HyperbolicPacking WP.V5.Stage1.DisjointCarriers
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.CoreMarking
open WP.V5.Local.BorderedSource WP.V5.Local.Statements WP.V5.Local.WPSource
open WP.V5.Local.CuspLabels WP.V5.Local.CutTree WP.V5.ActualCutFibre WP.V5.BoundaryRelabelProposal
open WP.V5.ReindexedCut WP.V5.Spectral.ActualCuspCountProof
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut FiniteCut.MarkedCut FiniteCut.GlobalFactory
open WP.Geometry.HyperbolicCusps

universe u v w
variable {Ψ : PsiTheory} {G : WeilPeterssonGeometry.{u,v} Ψ}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H} {hc : CompleteAmbient A}
  {SB : SourceBundle A hc} {W₀ : ClassicalWPSource SB} (J : ClassicalBorderedSlices W₀)

variable (R : CofiniteSurfaceGroup) (l : SL2Lift (Deck R.val))
  [DiscreteTopology l.group] [IsCancelSMul l.group ℍ] {n r : ℕ}
  (κ : Fin r → Classes.Primitive l.group) (hi : Injective κ)
  (hs : ∀ i, InjOn (OrbitSurface.projection l.group ∘ (Classes.representative l.group (κ i)).axis)
    (Ico 0 (Classes.length l.group (κ i))))
  (hd : ∀ i j, i ≠ j → Disjoint (Classes.trace l.group (κ i)) (Classes.trace l.group (κ j)))
  (hf : OrbitSurface.area l.group univ ≠ ⊤) (P₀ : PeripheralSystem R.val n)

local notation "β" => peripheralCuspClassEquiv R.val l P₀
local notation "D" => cutData l.group κ hi hs hd hf β
local notation "F" => orderedCut l.group κ
local notation "v[" c "]" => (componentEquiv l.group κ hi hs hd hf β).symm c
local notation "z[" c "]" => GlobalFactory.lift l.group F (v[c])
local notation "hz[" c "]" => GlobalFactory.lift_mem l.group F (v[c])
local notation "Γ[" c "]" => cutSurface R.val l F (z[c])
local notation "m[" c "]" => orderedNativeMixedLift R l κ hi hs hd hf β c
local notation "hSub[" c "]" => original_finite_cut_deck_inclusion R l F (z[c]) (Γ[c]) (m[c]) rfl
local notation "E[" c "]" => originalPieceCuspWallOrder D c
local notation "ce[" c "]" => (Fintype.equivFin {j : Fin n // (D).cuspVertex j = c}).symm
local notation "be[" c "]" => (Fintype.equivFin {j : Fin r × Fin 2 // (D).edgeVertex j = c}).symm
local notation "Q[" c "]" => orderedNativeMixedCusps R l κ hi hs hd hf β c (ce[c])
local notation "B[" c "]" => orderedNativeMixedBoundary R l κ hi hs hd hf β c (be[c])
local notation "label[" c "]" =>
  original_chamber_ambient_cusp_label R l F (z[c]) (Γ[c]) (m[c]) rfl (hz[c]) P₀ (Q[c])

/-- Restrict to every actual original chamber of the fixed reference cut.
The Borel marked chart of the child has exactly the prescribed boundary
vector formed from the same ambient primitive lengths in any given boundary order. -/
theorem original_reference_chamber_coordinates_reindex_of_marking
    (c : Fin (D).components) {g m : ℕ}
    (st : Stable g m) (e : Fin ((D).boundaryCount c) ≃ Fin m)
    (M : CoreMarking (W₀.typeData g m st).reference (Γ[c])
      (reindexPeripheral (W₀.typeData g m st).referencePeripheral ((E[c]).trans e)) (Q[c]) (B[c])) :
    let S := W₀.typeData g m st
    let e' := (E[c]).trans e
    ∃ (hLabel : ∀ j, pslConjugateOrInverse (P₀.generator ((label[c]) j))
        (markedChamberDeckEmbedding M (hSub[c])
          ((reindexPeripheral S.referencePeripheral e').generator (Fin.castAdd _ j))))
      (hN : (interior (CoreCover.coreDomain (Deck (Γ[c])))).Nonempty),
      Measurable (originalChamberJointCoordinates J st e' M (hSub[c]) hN (label[c]) hLabel
        (Z := univ)) ∧
      ∀ (rho : TotalRepresentation P₀ univ) (i : Fin m),
        ((originalChamberJointCoordinates J st e' M (hSub[c]) hN (label[c]) hLabel
          (Quot.mk _ rho)).1).val i =
          (D).boundaryLengths (fun j => physicalLength (rho.val.2.hom
            (nativeReferencePSLAxis R.val l (κ j)).deck)) c (e.symm i) := by
  let S := W₀.typeData g m st
  let e' := (E[c]).trans e
  let hCore := native_cofinite_pieceDomain_eq_core R l κ hs hd (z[c]) (hz[c])
  have hN : (interior (CoreCover.coreDomain (Deck (Γ[c])))).Nonempty :=
    hCore ▸ pieceDomain_interior_nonempty l.group F (z[c]) (hz[c])
  have hLabel (i : Fin (Fintype.card {j : Fin n // (D).cuspVertex j = c})) :
      pslConjugateOrInverse (P₀.generator ((label[c]) i))
        (markedChamberDeckEmbedding M (hSub[c])
          ((reindexPeripheral S.referencePeripheral e').generator (Fin.castAdd _ i))) :=
    pslConjugate_symm (pslConjugate_trans (pslConjugate_inclusion (hSub[c]) (M.cusp_labels i))
      (original_chamber_ambient_cusp_conjugacy R l F (z[c]) (Γ[c]) (m[c]) rfl (hz[c]) P₀ (Q[c]) i))
  refine ⟨hLabel,hN,measurable_originalChamberJointCoordinates J st e' M (hSub[c]) hN (label[c]) hLabel,fun rho i => ?_⟩
  refine (originalChamberJointCoordinates_lengths J st e' M (hSub[c]) hN (label[c]) hLabel rho i).trans ?_
  let ρ : BorderedWP.MarkedRepresentation P₀ rho.val.1.val := ⟨rho.val.2,rho.property⟩
  let x (j : Fin r) := physicalLength (rho.val.2.hom (nativeReferencePSLAxis R.val l (κ j)).deck)
  have hOrder := congrFun (originalPieceCuspWallOrder_length D c x) ((E[c]).symm (e.symm i))
  change (D).boundaryLengths x c ((E[c]) ((E[c]).symm (e.symm i))) = _ at hOrder
  rw [Equiv.apply_symm_apply] at hOrder
  rw [hOrder]
  change actualMarkedChamberLengths M (hSub[c]) ρ (label[c]) (e'.symm i) =
    Fin.append (fun _ : Fin (Fintype.card {j : Fin n // (D).cuspVertex j = c}) => (0 : ℝ))
      (fun j => x ((be[c]) j).val.1) (e'.symm i)
  induction e'.symm i using Fin.addCases with
  | left j =>
    rw [actualMarkedChamberLengths, Fin.append_left, Fin.append_left]
    exact (rho.val.1.property ((label[c]) j)).1 (mem_univ _)
  | right j =>
    rw [actualMarkedChamberLengths, Fin.append_right, Fin.append_right]
    change physicalLength (rho.val.2.hom (Subgroup.inclusion (hSub[c])
      (M.equivalence ((reindexPeripheral S.referencePeripheral e').generator (Fin.natAdd _ j))))) =
        x ((be[c]) j).val.1
    have hNamed := original_reference_chamber_ordered_boundary_word R l κ hi hs hd hf β c (be[c]) j
    have hMark := pslConjugate_inclusion (hSub[c]) (M.boundary_labels j)
    exact markedPhysicalLength_eq_of_signed_conjugate rho.val.2 (pslConjugate_trans hNamed (pslConjugate_symm hMark))

/-- Restrict to every actual original chamber of the fixed reference cut.
The Borel marked chart of the child has exactly the prescribed boundary
vector formed from the same ambient primitive lengths in any given boundary order. -/
theorem exists_original_reference_chamber_coordinates_reindex
    (c : Fin (D).components) {g m : ℕ}
    (st : Stable g m) (hGenus : (D).genus c = g)
    (e : Fin ((D).boundaryCount c) ≃ Fin m) :
    let S := W₀.typeData g m st
    let e' := (E[c]).trans e
    ∃ (M : CoreMarking S.reference (Γ[c]) (reindexPeripheral S.referencePeripheral e') (Q[c]) (B[c]))
      (hLabel : ∀ j, pslConjugateOrInverse (P₀.generator ((label[c]) j))
        (markedChamberDeckEmbedding M (hSub[c])
          ((reindexPeripheral S.referencePeripheral e').generator (Fin.castAdd _ j))))
      (hN : (interior (CoreCover.coreDomain (Deck (Γ[c])))).Nonempty),
      Measurable (originalChamberJointCoordinates J st e' M (hSub[c]) hN (label[c]) hLabel
        (Z := univ)) ∧
      ∀ (rho : TotalRepresentation P₀ univ) (i : Fin m),
        ((originalChamberJointCoordinates J st e' M (hSub[c]) hN (label[c]) hLabel
          (Quot.mk _ rho)).1).val i =
          (D).boundaryLengths (fun j => physicalLength (rho.val.2.hom
            (nativeReferencePSLAxis R.val l (κ j)).deck)) c (e.symm i) := by
  let S := W₀.typeData g m st
  let e' := (E[c]).trans e
  let hC := native_cofinite_pieceDomain_eq_core R l κ hs hd (z[c]) (hz[c])
  obtain ⟨M,_,_,_,_⟩ := original_chamber_joint_coordinates_all_types
    R l F (z[c]) (Γ[c]) (m[c]) rfl (hz[c]) P₀ (Q[c]) hf
    (orderedCut_simple l.group κ hs) (orderedCut_disjoint l.group κ hd) hC
    J st (B[c]) e' hGenus univ
  exact ⟨M,original_reference_chamber_coordinates_reindex_of_marking J R l κ hi hs hd hf P₀ c st e M⟩

/-- Restrict to every actual original chamber of the fixed reference cut.
The Borel marked chart of the child has exactly the prescribed boundary
vector formed from the same ambient primitive lengths. -/
theorem exists_original_reference_chamber_coordinates
    (c : Fin (D).components) (st : Stable ((D).genus c) ((D).boundaryCount c)) :
    let S := W₀.typeData ((D).genus c) ((D).boundaryCount c) st
    ∃ (M : CoreMarking S.reference (Γ[c]) (reindexPeripheral S.referencePeripheral (E[c])) (Q[c]) (B[c]))
      (hLabel : ∀ j, pslConjugateOrInverse (P₀.generator ((label[c]) j))
        (markedChamberDeckEmbedding M (hSub[c])
          ((reindexPeripheral S.referencePeripheral (E[c])).generator (Fin.castAdd _ j))))
      (hN : (interior (CoreCover.coreDomain (Deck (Γ[c])))).Nonempty),
      Measurable (originalChamberJointCoordinates J st (E[c]) M (hSub[c]) hN (label[c]) hLabel
        (Z := univ)) ∧
      ∀ (rho : TotalRepresentation P₀ univ) (i : Fin ((D).boundaryCount c)),
        ((originalChamberJointCoordinates J st (E[c]) M (hSub[c]) hN (label[c]) hLabel
          (Quot.mk _ rho)).1).val i =
          (D).boundaryLengths (fun j => physicalLength (rho.val.2.hom
            (nativeReferencePSLAxis R.val l (κ j)).deck)) c i := by
  exact exists_original_reference_chamber_coordinates_reindex J R l κ hi hs hd hf P₀ c st rfl (Equiv.refl _)

end WP.V5.GenuineChildCut
