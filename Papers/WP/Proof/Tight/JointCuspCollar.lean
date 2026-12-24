import Papers.WP.Proof.Tight.JointCuspCylinder

/-! Identify the whole deck group of an actual planar chamber with its stabilizer. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.V5.GenuineChildCut.CuspCollar
open Set Function MeasureTheory External
open scoped UpperHalfPlane MatrixGroups ENNReal
open WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.Local.BorderedSource WP.V5.Local.CutTree WP.V5.Local.CuspLabels
open WP.V5.Local.MarkedReference WP.V5.Stage1.DisjointCarriers
open WP.V5.Spectral.ActualCuspCountProof
open WP.V5.BoundaryRelabelProposal WP.V5.Local.CoreMarking WP.V5.ActualCutFibre WP.V5.ReindexedCut
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut FiniteCut.MarkedCut
open WP.Geometry.HyperbolicCusps
open WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
open WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic
open TightMoments WP.V5.Stage1.CoherentLift
open Protected CuspDefect CuspShore

open PrunedWeights WP.V5.Local.BorderedWP CuspAxisTest
open CuspChallenge WP.V5.Local.BasedCarrier
open scoped unitInterval
open CuspOrient CuspStraight CuspAtlas CuspPassage CuspSecant
open WP.V5.Local.Statements CuspPartition CuspInner
open CuspLens
open WP.V5.Local.CutNielsen

section

variable {Δ : SurfaceGroup} {r : ℕ} {S : CofiniteSurfaceGroup}
  (A : Fin r → PSLAxis Δ) (v : Vertex Δ A) (ι : Deck S.val →* Deck Δ)

def Full : Prop :=
  (∃ W : ℍ ≃ₜ ℍ, ∀ (d : Deck S.val) (z : ℍ), W ((d : PSL2) • z) = (ι d : PSL2) • W z) ∧
  ∀ d, componentAction Δ A d v = v ↔ ∃ u, ι u = d

theorem full {a k : ℕ} {P : PeripheralSystem S.val (a + k)}
    {Γ : SurfaceGroup} {Q : PeripheralSystem Γ a} {B : BoundarySystem Γ k}
    (M : CoreMarking S Γ P Q B) (h : Γ = componentSurface Δ A v)
    (hi : ∀ u, (ι u : PSL2) = (M.equivalence u : PSL2)) : Full A v ι := by
  subst Γ
  refine ⟨⟨M.plane, fun d z => ?_⟩, fun d => ?_⟩
  · rw [hi]
    exact M.equivariant d z
  rw [← mem_componentStabilizer_iff]
  constructor
  · intro hd
    let w : Deck (componentSurface Δ A v) := ⟨d.val, ⟨d, hd, rfl⟩⟩
    refine ⟨M.equivalence.symm w, Subtype.ext ?_⟩
    rw [hi, M.equivalence.apply_symm_apply]
  rintro ⟨u, rfl⟩
  obtain ⟨d, hd, he⟩ := Subgroup.mem_map.mp (M.equivalence u).property
  have he' : d = ι u := Subtype.ext (he.trans (hi u).symm)
  exact he' ▸ hd

end

variable (R : CofiniteSurfaceGroup) (l : SL2Lift (Deck R.val))
  [DiscreteTopology l.group] [IsCancelSMul l.group ℍ] {n r : ℕ}
  (P : PeripheralSystem R.val n) (κ : Fin r → Classes.Primitive l.group) (hi : Injective κ)
  (hs : ∀ i, InjOn (WP.Geometry.HyperbolicModel.OrbitSurface.projection l.group ∘
    (Classes.representative l.group (κ i)).axis) (Ico 0 (Classes.length l.group (κ i))))
  (hd : ∀ i j, i ≠ j → Disjoint (Classes.trace l.group (κ i)) (Classes.trace l.group (κ j)))
  (hf : WP.Geometry.HyperbolicModel.OrbitSurface.area l.group univ ≠ ⊤)

local notation "β" => peripheralCuspClassEquiv R.val l P
local notation "D" => cutData l.group κ hi hs hd hf β
local notation "A" => nativeReferencePSLAxis R.val l ∘ κ

set_option maxHeartbeats 2600000 in
-- Keep the exact labels of both kinds while passing to the whole stabilizer.
theorem planar (c : Fin (D).components) (hg : (D).genus c = 0) :
    ∃ (S : CofiniteSurfaceGroup) (Q : PeripheralSystem S.val ((D).boundaryCount c))
      (_ : ReferencePants S Q 0) (v : Vertex R.val (A)) (ι : Deck S.val →* Deck R.val),
      Full (A) v ι ∧
      (∀ s : {i : Fin n // (D).cuspVertex i = c},
        pslConjugateOrInverse (P.generator s.val)
          (ι (Q.generator (Fintype.equivFin ((D).Boundary c) (.inl s))))) ∧
      ∀ s : {i : Fin r × Fin 2 // (D).edgeVertex i = c},
        pslConjugateOrInverse ((A) s.val.1).deck
          (ι (Q.generator (Fintype.equivFin ((D).Boundary c) (.inr s)))) := by
  obtain ⟨J, _⟩ := exists_actual_canonical_positive_WP_bordered_slices
    jointGeometry.toIntersectionRealization actual_joint_cohomological_comparison
  have st := native_marked_vertex_stable l.group κ hi hs hd hf (β) c
  rw [hg] at st
  let e := Equiv.refl (Fin ((D).boundaryCount c))
  obtain ⟨M, _⟩ := exists_original_reference_chamber_coordinates_reindex
    J R l κ hi hs hd hf P c st hg e
  let v := originalNativeRegluingChamber R l P κ hi hs hd hf c
  let z := FiniteCut.GlobalFactory.lift l.group (orderedCut l.group κ)
    ((componentEquiv l.group κ hi hs hd hf (β)).symm c)
  let Γ := cutSurface R.val l (orderedCut l.group κ) z
  let hSub := original_finite_cut_deck_inclusion R l (orderedCut l.group κ) z Γ
    (orderedNativeMixedLift R l κ hi hs hd hf (β) c) rfl
  let ι := markedChamberDeckEmbedding (R := R) M hSub
  let Q := actualWPPeripheral 0 _ st
  refine ⟨_, Q, actualWPPants 0 _ st, v, ι, ?_, ?_, ?_⟩
  · exact full (A) v ι M
      (original_native_regluing_chamber_surface R l P κ hi hs hd hf c) (fun _ => rfl)
  · exact original_reference_marked_chamber_cusp_word_reindex R l κ hi hs hd hf P c e Q M
  exact original_reference_marked_chamber_boundary_word_reindex R l κ hi hs hd hf P c e Q M

end WP.V5.GenuineChildCut.CuspCollar
end
