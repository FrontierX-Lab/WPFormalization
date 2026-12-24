import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointFaceChamber

/-! Continuous trinion gauges for arbitrary nonnegative external lengths. -/


noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

open Set Function Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical.Face

open WP.V5.BoundaryRelabelProposal

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint
open WP.V5.Local.CutTree WP.V5.Local.BorderedSource WP.V5.Local.Statements
open WP.V5.Local.CuspLabels WP.V5.Local.CoreMarking WP.V5.Local.MarkedReference
open WP.V5.CutComponentFamily WP.V5.GenuineChildCut WP.V5.ReindexedCut
open WP.V5.Spectral.ActualCuspCountProof WP.V5.ActualCutFibre WP.V5.Stage1.DisjointCarriers
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut GlobalFactory MarkedCut
open WP.Geometry.HyperbolicCusps
open BorderedWP.TraceCoordinates (actual_original_pants_representations_conjugate)

variable {R : CofiniteSurfaceGroup} {g n : ℕ} {P : PeripheralSystem R.val n}
  (E : ReferencePants R P g)

local notation "I" => Fin (pantsDimension g n)
local notation "Γ" => R.val
local notation "A" => E.axis
local notation "V" => Vertex Γ A



variable {X : Type*} [TopologicalSpace X] {L : X → Fin n → ℝ}
    (ρ : ∀ x, BorderedWP.MarkedRepresentation P (L x))

private theorem prescribed_factory_vertex_of_lift (Δ : Subgroup SL(2, ℝ))
    (F : Finset (Classes.Primitive Δ)) (v : Components Δ F) :
    factoryVertex Δ F (lift Δ F v) (lift_mem Δ F v) = v := by
  unfold factoryVertex
  have he : (⟨OrbitSurface.projection Δ (lift Δ F v), lift_mem Δ F v⟩ : complement Δ F) =
      representative Δ F v := Subtype.ext (lift_project Δ F v)
  rw [he, representative_spec]

private theorem prescribed_factory_vertex_cast (Δ : Subgroup SL(2, ℝ))
    (F K : Finset (Classes.Primitive Δ)) (h : F = K) (z : ℍ)
    (hF : z ∈ FiniteCut.cutOpen Δ F) (hK : z ∈ FiniteCut.cutOpen Δ K) :
    Equiv.cast (congrArg (Components Δ) h) (factoryVertex Δ F z hF) = factoryVertex Δ K z hK := by
  subst K
  rfl

set_option maxHeartbeats 1800000 in
-- The original prescribed SL cut and the parent PSL cut determine the same chamber.
theorem chamber_exists
    (l : SL2Lift (Deck Γ)) [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
    (S : CofiniteSurfaceGroup) (Q : PeripheralSystem S.val 3) (pants : ReferencePants S Q 0)
    (hL : Continuous L)
    (hLen : ∀ i : I, Continuous fun x => physicalLength ((ρ x).val.hom (A i).deck))
    (v : V) : ∃ C : X → PSL2, InGauges E ρ v C := by
  classical
  let C := actualReferencePantsCut R l P E
  let κ := C.classes
  let hf := actual_reference_native_finite_area R l
  let β := peripheralCuspClassEquiv Γ l P
  let D := cutData l.group κ C.injective C.simple C.disjoint hf β
  let j := componentEquiv l.group κ C.injective C.simple C.disjoint hf β
  let F := orderedCut l.group κ
  let F' := orderedCut l.group (prescribedNativeTuple Γ l A)
  have hTuple : prescribedNativeTuple Γ l A = κ := funext fun i => (C.class_eq i).symm
  have hCut : F = F' := (congrArg (orderedCut l.group) hTuple).symm
  let e := (Equiv.cast (congrArg (Components l.group) hCut)).trans
    (originalNativeCutDownstairsVertexEquiv Γ l A)
  let c := j (e.symm (downstairsComponent Γ A v))
  let w := j.symm c
  let z := lift l.group F w
  have hz : z ∈ FiniteCut.cutOpen l.group F := lift_mem l.group F w
  have hz' : z ∈ FiniteCut.cutOpen l.group F' := hCut ▸ hz
  have hzV : z ∈ CutTree.cutOpen Γ A := (prescribedNativeTuple_cutOpen Γ l A) ▸ hz'
  let v₀ : V := ConnectedComponents.mk ⟨z, hzV⟩
  have hzRep : z ∈ CutTree.componentRegion Γ A v₀ := ⟨hzV, rfl⟩
  have hAt : e w = downstairsComponent Γ A v₀ := by
    have hW := prescribed_factory_vertex_of_lift l.group F w
    rw [← hW]
    change originalNativeCutDownstairsVertexEquiv Γ l A
      (Equiv.cast (congrArg (Components l.group) hCut) (factoryVertex l.group F z hz)) = _
    rw [prescribed_factory_vertex_cast l.group F F' hCut z hz hz']
    exact originalNativeCutDownstairsVertexEquiv_factoryVertex Γ l A v₀ z hzRep
  have hv : downstairsComponent Γ A v₀ = downstairsComponent Γ A v := by
    rw [← hAt]
    dsimp only [w, c]
    rw [j.symm_apply_apply, e.apply_symm_apply]
  obtain ⟨d, hd⟩ :=
    (CutTree.Classical.downstairs_component_orbit Γ A ⟨E.simple, E.disjoint⟩ v₀ v).mp hv
  rw [← hd]
  suffices h : ∃ C : X → PSL2, InGauges E ρ v₀ C from
    h.elim (fun _ hh => ⟨_,hh.transport E ρ d⟩)
  have hTop := actual_pants_cut_boundaryCount_eq_three l.group κ C.injective C.simple
    C.disjoint hf β E.stable rfl C.component_count C.component_topology c
  let a := Fintype.card {s : Fin n // D.cuspVertex s = c}
  let b := Fintype.card {s : I × Fin 2 // D.edgeVertex s = c}
  let ec := (Fintype.equivFin {s : Fin n // D.cuspVertex s = c}).symm
  let fc := (Fintype.equivFin {s : I × Fin 2 // D.edgeVertex s = c}).symm
  let eq : Fin (a+b) ≃ Fin 3 := (originalPieceCuspWallOrder D c).trans (finCongr hTop.1)
  let Γc := cutSurface Γ l F z
  let m := orderedNativeMixedLift R l κ C.injective C.simple C.disjoint hf β c
  let hSub := original_finite_cut_deck_inclusion R l F z Γc m rfl
  let Qc := orderedNativeMixedCusps R l κ C.injective C.simple C.disjoint hf β c ec
  let Bc := orderedNativeMixedBoundary R l κ C.injective C.simple C.disjoint hf β c fc
  let P' := reindexPeripheral Q eq
  obtain ⟨M, _, _, _⟩ := ordered_native_mixed_chamber_marked_point R l κ C.injective C.simple
    C.disjoint hf β c ec fc S P' (reindexReferencePants Q eq pants) hTop.2
  let label (i : Fin a) := (ec i).val
  let ψ := markedChamberDeckEmbedding (R := R) M hSub
  have hLabel (i : Fin a) : pslConjugateOrInverse (P.generator (label i))
      (ψ (P'.generator (Fin.castAdd b i))) :=
    pslConjugate_trans (ordered_native_mixed_cusp_ambient_signed_word R l P κ C.injective C.simple
      C.disjoint hf c ec i) (pslConjugate_symm (pslConjugate_inclusion hSub (M.cusp_labels i)))
  have hCore := native_cofinite_pieceDomain_eq_core R l κ C.simple C.disjoint z hz
  have hN : (interior (CoreCover.coreDomain (Deck Γc))).Nonempty :=
    hCore ▸ pieceDomain_interior_nonempty l.group F z hz
  let cLen (x : X) := actualMarkedChamberLengths M hSub (ρ x) label
  have hBoundary (i : Fin b) : pslConjugateOrInverse (A (fc i).val.1).deck
      (ψ (P'.generator (Fin.natAdd a i))) := by
    let j := (fc i).val.1
    have hNative : pslConjugateOrInverse (A j).deck (nativeReferencePSLAxis Γ l (κ j)).deck := by
      apply (referenceWordClass_eq_iff _ _).mp
      rw [show κ j = _ from C.class_eq j]
      exact (original_referenceWordClass_native_axis Γ l (A j)).symm
    have hB := original_reference_chamber_ordered_boundary_word R l κ C.injective
      C.simple C.disjoint hf β c fc i
    have hM := pslConjugate_inclusion hSub (M.boundary_labels i)
    exact pslConjugate_trans hNative (pslConjugate_trans hB (pslConjugate_symm hM))
  have hLen' : Continuous cLen := by
    refine continuous_pi fun i => ?_
    refine Fin.addCases (motive := fun j => Continuous fun x => cLen x j) (fun j => ?_)
      (fun j => ?_) i
    · simp only [cLen, actualMarkedChamberLengths, Fin.append_left]
      exact (continuous_apply (label j)).comp hL
    · apply (hLen (fc j).val.1).congr
      intro x
      simp only [cLen,actualMarkedChamberLengths,Fin.append_right]
      exact (markedPhysicalLength_eq_of_signed_conjugate (ρ x).val (hBoundary j)).symm
  let J := originalNativePieceStabilizerEquiv Γ l A v₀ z hzRep
  have hGroups : pieceGroup l.group F z = pieceGroup l.group F' z :=
    congrArg (fun K => pieceGroup l.group K z) hCut
  let eDeck := (M.equivalence.trans m.equivalence.symm).trans
    ((MulEquiv.subgroupCongr hGroups).trans J)
  have hI : (Subgroup.subtype _ |>.comp eDeck.toMonoidHom) = ψ := by
    ext t
    change (l.equivalence ⟨(m.equivalence.symm (M.equivalence t)).val, _⟩ : PSL2) =
      (M.equivalence t : PSL2)
    rw [← l.projects, m.projects, m.equivalence.apply_symm_apply]
  let ell (x : X) := cLen x ∘ eq.symm
  have hℓ : Continuous ell := continuous_pi fun j => (continuous_apply (eq.symm j)).comp hLen'
  apply chamber_of_model E ρ v₀ S Q pants eDeck ell hℓ
  intro x
  have he : ell x ∘ eq = cLen x := funext fun i => congrArg (cLen x) (eq.symm_apply_apply i)
  rw [hI]
  exact unindexMixedAdmissible Q eq (ell x) _ (he.symm ▸
    actual_markedChamber_restriction_mixedAdmissible M hSub (ρ x) label hLabel hN)

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical.Face
