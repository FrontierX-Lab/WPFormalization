import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanShoreWall

/-! The marked generators give a relation with the actual oriented cuff signs. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter WP.Geometry.Cohomology
open scoped Topology ContDiff ENNReal

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale MeasureTheory WP.External.TopPairing WP.External
open OpenSmoothChartArrows WP.V5.GenuineChildCut Set
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Statements WP.V5.Local.Representation
open WP.V5.Local.Joint WPSource

namespace Physical.Holonomy.Goldman.Periods

open Pieces Pieces.Moving.FibreIntegral Physical.Liouville BorderedWP Origin
open scoped Matrix.Norms.Elementwise


open WP WP.External WP.V5.Local.BorderedSource WP.V5.BoundaryRelabelProposal
  WP.V5.Local.ConformalWitness.ScreenedFiniteCap
open WP.V5.Local.CoreMarking WP.V5.Local.CoreCover WP.V5.Local.CuspLabels
open WP.V5.Stage1.DisjointCarriers WP.V5.Stage1.CoherentLift WP.V5.Spectral.ActualCuspCountProof
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut FiniteCut.MarkedCut
open WP.Geometry.HyperbolicCusps
open scoped UpperHalfPlane MatrixGroups

open WP.V5.ActualCutFibre WP.V5.ReindexedCut WP.External.HyperbolicPacking
open FiniteCut.GlobalFactory WP.V5.Local.Statements WP.V5.Local.BorderedSource

open WP.V5.Stage1.FermiCollar
open scoped Pointwise
namespace Shore

variable (R : CofiniteSurfaceGroup) (l : SL2Lift (Deck R.val))
  [DiscreteTopology l.group] [IsCancelSMul l.group ℍ] {n r : ℕ}
  (κ : Fin r → Classes.Primitive l.group) (hi : Function.Injective κ)
  (hs : ∀ i, InjOn (OrbitSurface.projection l.group ∘ (Classes.representative l.group (κ i)).axis)
    (Ico 0 (Classes.length l.group (κ i))))
  (hd : ∀ i j, i ≠ j → Disjoint (Classes.trace l.group (κ i)) (Classes.trace l.group (κ j)))
  (hf : OrbitSurface.area l.group univ ≠ ⊤) (P₀ : PeripheralSystem R.val n)

local notation "β" => peripheralCuspClassEquiv R.val l P₀
local notation "D" => cutData l.group κ hi hs hd hf β
local notation "F" => orderedCut l.group κ
set_option quotPrecheck false
local notation "v[" c "]" => (componentEquiv l.group κ hi hs hd hf β).symm c
local notation "z[" c "]" => GlobalFactory.lift l.group F (v[c])
local notation "Γ[" c "]" => cutSurface R.val l F (z[c])
local notation "m[" c "]" => orderedNativeMixedLift R l κ hi hs hd hf β c
local notation "hSub[" c "]" => original_finite_cut_deck_inclusion R l F (z[c]) (Γ[c]) (m[c]) rfl


local notation "vS[" s "]" => OppositeRegluing.sideDeck l.group κ hi hs hd hf β (s).1 (s).2
local notation "wS[" s "]" => l.equivalence (cutLiftGenerator l.group (κ (s).1) (vS[s]))


local notation "C[" c "]" => {j : Fin n // (D).cuspVertex j = c}
local notation "E[" c "]" => {j : Fin r × Fin 2 // (D).edgeVertex j = c}

set_option maxHeartbeats 1300000 in
-- This applies also when two half-walls of a single cuff belong to the same component.
theorem component_relation (hP : ∀ i, PositiveParabolicPSL (P₀.generator i : PSL2))
    (c : Fin (D).components) (h₀ : 2 < 2 * (D).genus c + (D).boundaryCount c)
    (hB : (∏ i, Abelianization.of ((actualWPPeripheral _ _ h₀).generator i)) = 1) :
    ∃ (p : C[c] → Deck (Γ[c])) (q : E[c] → Deck (Γ[c])),
      ((∏ i, Abelianization.of (p i)) * (∏ j, Abelianization.of (q j)) = 1) ∧
      (∀ i, IsConj (P₀.generator i.val) (Subgroup.inclusion (hSub[c]) (p i))) ∧
      (∀ j, Subgroup.inclusion (hSub[c]) (q j) =
        if finTwoEquiv j.val.2 then (wS[j.val])⁻¹ else (wS[j.val])) := by
  let T := actualWPReference _ _ h₀
  let Q := actualWPPeripheral _ _ h₀
  let A := actualWPPants _ _ h₀
  have hQ := actualWPPeripheral_positive _ _ h₀
  obtain ⟨M,ρ,hρ,_⟩ :=
    original_refined_cut_has_prescribed_marked_piece_of_reference R l κ hi hs hd hf β c T Q A
  let e := Fintype.equivFin ((D).Boundary c)
  let G (i : (D).Boundary c) := M.equivalence (Q.generator (e i))
  have hρ' (w) : ρ.val.hom w = (M.equivalence w : PSL2) := by rw [hρ]; rfl
  have he (j : E[c]) : ∃ x : Deck (Γ[c]), IsConj (G (.inr j)) x ∧
      Subgroup.inclusion (hSub[c]) x =
        if finTwoEquiv j.val.2 then (wS[j.val])⁻¹ else (wS[j.val]) := by
    rcases j with ⟨s,rfl⟩
    obtain ⟨p,hp,hp'⟩ := original_reference_stock_cusp_to_halfwall R l κ hi hs hd hf β s Q
      (Equiv.refl _) M
    refine oriented_wall R l κ hi hs hd hf P₀ Q ρ s M.equivalence hρ' _ (hQ _) p hp ?_
    rw [cutLiftGenerator,map_mul,map_mul,map_inv]
    exact hp'
  choose q hq ha using he
  refine ⟨fun i => G (.inl i),q,?_,?_,ha⟩
  · have h := congrArg (Abelianization.lift (Abelianization.of.comp M.equivalence.toMonoidHom)) hB
    rw [map_prod,map_one] at h
    have h' : (∏ i : C[c] ⊕ E[c], Abelianization.of (G i)) = 1 := (e.prod_comp
      (fun i => Abelianization.of (M.equivalence (Q.generator i)))).trans h
    rw [Fintype.prod_sum_type] at h'
    refine Eq.trans ?_ h'
    apply congrArg (fun z => (∏ i : C[c], Abelianization.of (G (.inl i))) * z)
    exact Finset.prod_congr rfl fun i _ => (map_conjugate_ends Abelianization.of (hq i)).symm
  intro i
  exact native_label Q ρ M.equivalence hρ' _ (hQ _) (hSub[c]) _ (hP i.val)
    (original_reference_marked_chamber_cusp_word R l κ hi hs hd hf P₀ c Q M i)

end Shore

end Physical.Holonomy.Goldman.Periods
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
