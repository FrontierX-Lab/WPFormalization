import Papers.WP.Proof.Local.DisjointCarriers.ReferenceFixedPhaseGraphReadout
import Papers.WP.Proof.Local.DisjointCarriers.PrescribedTreeDevelopment

/-! With one chosen tree, all physical phases keep the original based
words and recover the exact initial deck placement. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Stage1.DisjointCarriers.ReferencePantsGraphFrames

open WP.External WP.External.HyperbolicPacking WP.V5.GenuineChildCut
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.BasedCarrier
open WP.V5.Local.Joint WP.RandomGeometry.PlanarCut WP.Geometry.HyperbolicModel.Axial
open GraphSeam

variable {n r : ℕ} {D : MulticurveCutData n r} {x : PositiveLengths r}
  {R : Fin D.components → CofiniteSurfaceGroup}
  {P : ∀ c, PeripheralSystem (R c).val (D.boundaryCount c)}
  {ρ : ∀ c, BorderedWP.MarkedRepresentation (P c) (D.boundaryLengths x.val c)}
  {s : Fin r → ℝ} (F : ReferencePantsGraphFrames D x P ρ s)
  (hPrim : ∀ e j, prescribedReferenceCuffDeck D x P ρ e j ^ F.sign e j =
    physicalAxisTranslation (F.frame e j) (x.val e))

set_option maxHeartbeats 1200000 in
-- Specialize a continuous placed word in the same original real frame.
/-- Choose the moving placement on the given originally labelled tree
and recover the literal initial placement from its normalized edge equations. -/
theorem exists_actual_reference_fixed_phase_tree_placement
    (T : SimpleGraph (Fin D.components)) (hT : T.IsTree) (label : T.edgeSet → Fin r)
    (hLabel : ∀ e, edgePair D (label e) = e.val)
    (root : Fin D.components) (q₀ : Fin D.components → PSL2) (hRoot₀ : q₀ root = 1)
    (hTree₀ : ∀ e, q₀ (D.edgeVertex (label e, 1)) * F.motion (label e) =
      q₀ (D.edgeVertex (label e, 0))) :
    ∃ q : Fin D.components → C((Fin r → ℝ), PSL2),
      q root = 1 ∧ (∀ c, q c s = q₀ c) ∧
      (∀ e t, q (D.edgeVertex (label e, 1)) t *
        (F.withPhysicalPhase hPrim t).motion (label e) = q (D.edgeVertex (label e, 0)) t) ∧
      ∀ a b, ∃ w : Word (referenceFixedPhaseContinuousAlgebra F hPrim q) a b, w.eval = 1 := by
  let g (i : Fin r) : C((Fin r → ℝ), PSL2) :=
    ⟨fun t => (F.withPhysicalPhase hPrim t).motion i,
      F.continuous_withPhysicalPhase_motion hPrim i⟩
  obtain ⟨q,hRoot,hSew⟩ := placement_on_original_labelled_tree D T hT label hLabel root g
  have hTree (e : T.edgeSet) (t : Fin r → ℝ) :
      q (D.edgeVertex (label e, 1)) t * (F.withPhysicalPhase hPrim t).motion (label e) =
        q (D.edgeVertex (label e, 0)) t := congrArg (fun u : C((Fin r → ℝ), PSL2) => u t) (hSew e)
  let ratio (c : Fin D.components) : PSL2 := q c s * (q₀ c)⁻¹
  have hAdj {a b : Fin D.components} (hab : T.Adj a b) : ratio a = ratio b := by
    let e : T.edgeSet := ⟨s(a, b), T.mem_edgeSet.mpr hab⟩
    let i := label e
    have he : ratio (D.edgeVertex (i, 0)) = ratio (D.edgeVertex (i, 1)) := by
      dsimp only [ratio, i]
      rw [← hTree e s, F.withPhysicalPhase_motion_same hPrim, ← hTree₀ e]
      group
    obtain ⟨ha,hb⟩ | ⟨ha,hb⟩ := Sym2.eq_iff.mp (hLabel e)
    · change D.edgeVertex (i, 0) = a at ha
      change D.edgeVertex (i, 1) = b at hb
      rwa [ha,hb] at he
    · change D.edgeVertex (i, 0) = b at ha
      change D.edgeVertex (i, 1) = a at hb
      rw [ha,hb] at he
      exact he.symm
  have hPlace (c : Fin D.components) : q c s = q₀ c := by
    have hPath := hT.connected.preconnected root c
    rw [SimpleGraph.reachable_iff_reflTransGen] at hPath
    have he : ratio root = ratio c := by
      induction hPath with
      | refl => rfl
      | tail _ hab ih => exact ih.trans (hAdj hab)
    dsimp only [ratio] at he
    rw [hRoot₀,hRoot,inv_one,mul_one] at he
    exact mul_inv_eq_one.mp he.symm
  refine ⟨q,hRoot,hPlace,hTree,?_⟩
  apply actual_spanning_tree_identity_words_of_group D
    (referenceFixedPhaseContinuousAlgebra F hPrim q) (fun _ => rfl) (fun _ => rfl)
    T hT label hLabel
  intro e j
  apply ContinuousMap.ext
  intro t
  fin_cases j
  · change (q (D.edgeVertex (label e, 1)) t * (F.withPhysicalPhase hPrim t).motion (label e) *
      (q (D.edgeVertex (label e, 0)) t)⁻¹)⁻¹ = 1
    rw [hTree e t,mul_inv_cancel,inv_one]
  · change q (D.edgeVertex (label e, 1)) t * (F.withPhysicalPhase hPrim t).motion (label e) *
      (q (D.edgeVertex (label e, 0)) t)⁻¹ = 1
    rw [hTree e t,mul_inv_cancel]

end WP.V5.Stage1.DisjointCarriers.ReferencePantsGraphFrames
