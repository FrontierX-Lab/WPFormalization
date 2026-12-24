import Papers.WP.Proof.Local.TwoRootOriginalNonleading.Kernel
import Papers.WP.Proof.Local.TwoRootIndependentKernel.Coverage
import Papers.WP.Proof.Local.TwoRootJointMatching.Labels

/-! Every nonzero allocation of the original nonleading two-root kernel
comes from a unique physical cut class, with both original roots and
the complete ordered matching. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set MeasureTheory
open scoped ENNReal BigOperators
universe u v w z
namespace WP.V5.Stage1.JointPositiveKernel

open WP.External WP.V5.Local WP.V5.Local.TupleIntegral WP.V5.RawFibre WP.V5.GenuineChildCut
open WP.V5.SourceSlotRealization WP.V5.Local.CutSlot WP.V5.CutEdgeReindex
open WP.V5.Stage1.TwoRootSkeleton WP.V5.Stage1.OrderedPairCut WP.V5.Stage1.RootedMatchingIndex
open WP.V5.Stage1.JointMatching WP.V5.Stage1.PooledPair WP.V5.Stage1.PairCatalogue

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u, v} P} (F : FibreFamily G)
  (g M : ℕ) {n r k₁ k₂ : ℕ} (p : SlotPattern (k₁ + k₂))
  (a : (Fin (Fintype.card (Vertex p) + 1) → ℕ) × (Fin n → Fin (Fintype.card (Vertex p) + 1)))
  (e : Fin r ≃ Fin (Fintype.card (SlotPattern.Edge p))) (x : PositiveLengths r)
  (R S : ℝ) (hR : 0 ≤ R) (hS : 0 ≤ S) (j k : ℕ) (hj : 0 < j) (hk : 0 < k)
  (f : BorelWindowTest R j) (q : BorelWindowTest S k)

local notation "E" => (twoRootSkeleton p e).cutData a.1 a.2
local notation "K" => nonleadingAllocationKernel F g M p a e x R S hR hS j k hj hk f q

open scoped Classical in
/-- Positivity of the original kernel proves every original discrete
eligibility test, including stability for the exterior pieces. -/
theorem nonleading_allocation_support (hK : K ≠ 0) :
    (∀ v, WP.Stable ((E).genus v) ((E).boundaryCount v)) ∧ (E).ConnectedWithin Finset.univ ∧
      (∑ v : Fin (E).components, (E).genus v)+r+1 = g+(E).components ∧
      NonleadingPairEligible E M (selectedRoots p) := by
  have hl : ¬cutAllocationLeading E {selectedRoots p 0,selectedRoots p 1} := by
    intro h
    exact hK (by simp only [nonleadingAllocationKernel,ite_eq_left h])
  have ha : admissiblePositiveKernel F g M p a e x R S hR hS j k hj hk f q ≠ 0 := by
    simpa only [nonleadingAllocationKernel,ite_eq_right hl] using hK
  have hTests :
      ((∑ v, a.1 v)+r+1 = g+(Fintype.card (Vertex p)+1)) ∧
        (∀ i : Fin 2, 2*a.1 (selectedRoots p i)+(E).boundaryCount (selectedRoots p i) ≤ M+2) ∧
        (twoRootSkeleton p e).Connected := by
    by_contra h
    exact ha (by simp only [admissiblePositiveKernel,ite_eq_right h])
  have hSt : ∀ v, WP.Stable ((E).genus v) ((E).boundaryCount v) := by
    by_contra h
    exact ha (by
      simp only [admissiblePositiveKernel, ite_eq_left hTests, independentPositiveKernel,
        dite_eq_right h])
  refine ⟨hSt,hTests.2.2,hTests.1,⟨?_,hl⟩⟩
  exact ⟨selectedRoots_injective p,hTests.2.1,independent_two_root_edge_cover p e⟩

variable {H : HyperbolicCurveGeometry.{u, v, w} G} (T : MulticurveTopology.{u, v, w, z} G H)

set_option maxHeartbeats 1000000 in
-- The realizing cut carries the original vertex equivalences and both indexed root labels.
open scoped Classical in
/-- The whole nonzero nominal allocation locus is coextensive with its
original physical orbit/root catalogue. The realized orbit is unique and
all individual cusp and edge labels are preserved by its rooted matching. -/
theorem nonzero_nonleading_allocation_realized (hK : K ≠ 0) :
    ∃! o : T.Orbit g n r,
      ∃ roots : Fin 2 → Fin (T.cut o).components,
        NonleadingPairEligible (T.cut o) M roots ∧
        Fintype.card (CarrierSide (T.cut o) (roots 0)) = k₁ ∧
        Fintype.card (CarrierSide (T.cut o) (roots 1)) = k₂ ∧
        Nonempty (RootedMatching (T.cut o) E roots (selectedRoots p)) := by
  obtain ⟨hSt, hConn, hEuler, hEligible⟩ :=
    nonleading_allocation_support F g M p a e x R S hR hS j k hj hk f q hK
  obtain ⟨o,⟨I⟩⟩ := T.cut_realizes E hSt hConn hEuler
  let rho (i : Fin 2) := I.vertexEquiv (selectedRoots p i)
  have hRho : NonleadingPairEligible (T.cut o) M rho :=
    (nonleadingPairEligible_isomorphism I M (selectedRoots p)).mp hEligible
  let A : RootedMatching (T.cut o) E rho (selectedRoots p) :=
    ⟨I.symm, fun i => I.vertexEquiv.symm_apply_apply _⟩
  have hr : (fun i : Fin 2 => if i=0 then rho 0 else rho 1) = rho := by
    funext i
    fin_cases i <;> simp
  let B : RootedMatching (T.cut o) E (fun i => if i=0 then rho 0 else rho 1) (selectedRoots p) :=
    hr.symm ▸ A
  let N := (completeAllocationMatchingEquiv (T.cut o) (rho 0) (rho 1) p).symm ⟨a,e,B⟩
  let labels := physicalLabels (T.cut o) (rho 0) (rho 1) ⟨p,N⟩
  refine ⟨o,⟨rho,hRho,?_,?_,⟨A⟩⟩,?_⟩
  · simpa only [Fintype.card_fin] using Fintype.card_congr labels.1.symm
  · simpa only [Fintype.card_fin] using Fintype.card_congr labels.2.symm
  · rintro o' ⟨rho',_,_,_,⟨B'⟩⟩
    exact T.cut_classifies o' o ⟨B'.val.trans I⟩

end WP.V5.Stage1.JointPositiveKernel
