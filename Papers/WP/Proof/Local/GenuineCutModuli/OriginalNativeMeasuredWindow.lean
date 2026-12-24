import Papers.WP.Proof.Local.GenuineCutModuli.OriginalMarkedWindowChildReadoutGeneral

/-! Carry the same chosen actual child readout across the equality
between the native primitive classes and the physical parent cuffs. -/

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency true

open Set Function Topology MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal BigOperators

namespace WP.V5.GenuineChildCut

open WP WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.Local.BorderedSource WP.V5.Local.CoreMarking WP.V5.Local.CuspLabels
open WP.V5.Local.CutTree WP.V5.Local.MarkedReference WP.V5.Spectral.ActualCuspCountProof
open WP.V5.BoundaryRelabelProposal WP.V5.ActualCutFibre
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.DisjointCarriers WP.V5.Stage1.TrueCutRecording
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut FiniteCut.MarkedCut FiniteCut.GlobalFactory
open WP.Geometry.HyperbolicCusps

universe u v w
variable {Ψ : PsiTheory} {G : WeilPeterssonGeometry.{u,v} Ψ}
  {H : HyperbolicCurveGeometry.{u,v,w} G} (A : AmbientRealization H) (hc : CompleteAmbient A)
  {SB : SourceBundle A hc} (W : ClassicalWPSource SB) (Slices : ClassicalBorderedSlices W)
  {g n r : ℕ} (hg : Stable g n) (D : MulticurveCutData n r)
  (stable : ∀ c, Stable (D.genus c) (D.boundaryCount c))

local notation "S" => W.typeData g n hg
local notation "R" => (S).reference.val
local notation "P" => (S).referencePeripheral
local notation "Z" => (Slices.typeSource g n hg).family.zero

variable (l : SL2Lift (Deck (W.typeData g n hg).reference.val)) [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
  (κ : Fin r → Classes.Primitive l.group) (hi : Injective κ)
  (hs : ∀ i, InjOn (OrbitSurface.projection l.group ∘ (Classes.representative l.group (κ i)).axis)
    (Ico 0 (Classes.length l.group (κ i))))
  (hd : ∀ i j, i ≠ j → Disjoint (Classes.trace l.group (κ i)) (Classes.trace l.group (κ j)))

local notation "β₀" => peripheralCuspClassEquiv R l P
local notation "hf" => actual_reference_native_finite_area (S).reference l
local notation "D₀" => cutData l.group κ hi hs hd hf β₀
local notation "F₀" => orderedCut l.group κ
local notation "z[" c "]" => GlobalFactory.lift l.group F₀ ((componentEquiv l.group κ hi hs hd hf β₀).symm c)
local notation "Γ[" c "]" => cutSurface R l F₀ (z[c])
local notation "m[" c "]" => orderedNativeMixedLift (S).reference l κ hi hs hd hf β₀ c
local notation "hSub[" c "]" => original_finite_cut_deck_inclusion (S).reference l F₀ (z[c]) (Γ[c]) (m[c]) rfl
local notation "Q[" c "]" => orderedNativeMixedCusps (S).reference l κ hi hs hd hf β₀ c
  (Fintype.equivFin {i : Fin n // (D₀).cuspVertex i = c}).symm
local notation "B[" c "]" => orderedNativeMixedBoundary (S).reference l κ hi hs hd hf β₀ c
  (Fintype.equivFin {i : Fin r × Fin 2 // (D₀).edgeVertex i = c}).symm
local notation "label[" c "]" => original_chamber_ambient_cusp_label (S).reference l F₀ (z[c]) (Γ[c]) (m[c])
  rfl (GlobalFactory.lift_mem l.group F₀ ((componentEquiv l.group κ hi hs hd hf β₀).symm c)) P (Q[c])
local notation "child[" t "]" => W.typeData (D.genus t) (D.boundaryCount t) (stable t)

/-- The exact chosen native marked restrictions together with the same
physical boundary vector and same original positive coordinates. -/
def OriginalNativeMarkedWindowCoordinates (I : (D₀).Isomorphism D)
    (U : MarkedClass P → MarkedParameters W D stable) : Prop :=
  let x := markedReferenceLengths Z l (nativeReferencePSLAxis R l ∘ κ)
  let putZero := markedSlice P (zeroFace n) ∘ (Z).marked.symm
  (∀ p, (U p).1 = x p) ∧ ∀ t : Fin D.components,
    let c := I.symm.vertexEquiv t
    let e := (originalPieceCuspWallOrder D₀ c).trans ((I.symm.boundaryIndexEquiv t).symm)
    ∃ (M : CoreMarking (child[t]).reference (Γ[c])
        (reindexPeripheral (child[t]).referencePeripheral e) (Q[c]) (B[c]))
      (hLabel : ∀ j, pslConjugateOrInverse ((P).generator ((label[c]) j))
        (markedChamberDeckEmbedding M (hSub[c])
          ((reindexPeripheral (child[t]).referencePeripheral e).generator (Fin.castAdd _ j))))
      (hN : (interior (CoreCover.coreDomain (Deck (Γ[c])))).Nonempty),
      ∀ p,
        let u := originalChamberJointCoordinates Slices (stable t) e M (hSub[c]) hN (label[c]) hLabel (putZero p)
        u.1.val = D.boundaryLengths (x p).val t ∧
          ((Slices.typeSource _ _ (stable t)).family.coordinates _
            (cutLengthFace D (U p).1 t).nonnegative).chart ((U p).2 t) = u.2

/-- Identical primitive classes transport precisely this same marked map
to the original physical window. -/
theorem exists_original_marked_window_child_map_of_native_measured_coordinates
    (a : Fin r → PSLAxis (W.typeData g n hg).reference.val)
    (ha : IsSimpleCut (W.typeData g n hg).reference.val a)
    (hκ : κ = prescribedNativeTuple R l a)
    (I : (D₀).Isomorphism D) (U : MarkedClass P → MarkedParameters W D stable)
    (hU : OriginalNativeMarkedWindowCoordinates A hc W Slices hg D stable l κ hi hs hd I U)
    (β : ∀ parent : G.Moduli g n (fun _ => (0 : ℝ)),
      Fin n ≃ ParabolicCuspClass (chosenSourceLift (A.model g n parent).surface).group)
    (hLabels : SourceLabelsAgree A hc β W hg) :
    let h := prescribedNativeTuple_simple_disjoint R l a ha
    ∃ _ : (cutData l.group (prescribedNativeTuple R l a) h.1 h.2.1 h.2.2 hf β₀).Isomorphism D,
      OriginalMarkedWindowChildMap A hc W Slices hg β D stable a U := by
  subst κ
  exact ⟨I,original_marked_window_child_map_of_reference_coordinates A hc W Slices hg l a ha β D I stable
    hLabels U hU⟩

end WP.V5.GenuineChildCut
