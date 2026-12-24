import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealLeadingStockSeparation

/-! Join the full disjoint child families in the prescribed parent order. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function
open scoped UpperHalfPlane MatrixGroups

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Leading.Fixed

open WP.V5.GenuineChildCut WP.V5.CutComponentFamily WP.V5.Local.CutTree
open WP WP.External WP.External.HyperbolicPacking WP.V5.Stage1.DisjointCarriers
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.CoreMarking
open WP.V5.Local.BorderedSource WP.V5.Local.WPSource WP.V5.Local.MarkedReference
open WP.V5.Local.CuspLabels WP.V5.ReindexedCut WP.V5.ActualCutFibre WP.V5.BoundaryRelabelProposal
open WP.V5.Spectral.ActualCuspCountProof
open WP.V5.Stage1.CoherentLift WP.V5.Local.ConformalWitness.CuspDiskFamily
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut MarkedCut GlobalFactory
open ConvexDomain PhysicalCuspLabels
open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicModel.CompleteFiniteType
open WP.Geometry.HyperbolicGaussBonnet
open WP.Topology.StandardOrientable

open WP.Geometry.HyperbolicGaps.Normal.BasedPair

open WP.V5.Local.CutNielsen WP.V5.Local.BasedCarrier WP.V5.Local.Statements
namespace Trinion.Stock

variable {S : Fixed} {r : ℕ} (l : SL2Lift (Deck S.Source.val))
  [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
local notation "Γ" => S.Source.val

include l in
theorem join {T : Type} (d : T → ℕ) (a : Fin r → PSLAxis Γ) (ha : IsSimpleCut Γ a)
    (b : ∀ u, Fin (d u) → PSLAxis Γ) (hb : ∀ u, IsSimpleCut Γ (b u))
    (hCross : ∀ u j i, Disjoint (pslAxisTrace Γ (a i)) (pslAxisTrace Γ (b u j)))
    (hApart : ∀ u t, u ≠ t → ∀ i j,
      Disjoint (pslAxisTrace Γ (b u i)) (pslAxisTrace Γ (b t j)))
    (s : Fin (pantsDimension S.g S.n) ≃ Fin r ⊕ (Σ u, Fin (d u))) :
    ∃ E : S.Decomposition, (∀ i, E.axis (s.symm (.inl i)) = a i) ∧
      ∀ u j, E.axis (s.symm (.inr ⟨u,j⟩)) = b u j := by
  let A : Fin r ⊕ (Σ u, Fin (d u)) → PSLAxis Γ :=
    Sum.elim a (fun e => b e.1 e.2)
  have hA : IsSimpleCut Γ (A ∘ s) := by
    constructor
    · intro i
      simp only [comp_apply]
      rcases s i with j | ⟨u,j⟩
      · exact ha.1 j
      · exact (hb u).1 j
    intro i j hij
    have h := s.injective.ne hij
    simp only [comp_apply]
    revert h
    rcases s i with m | ⟨u,m⟩ <;> rcases s j with n | ⟨t,n⟩ <;> intro h
    · exact ha.2 m n (fun e => h (congrArg Sum.inl e))
    · exact hCross t n m
    · exact (hCross u m n).symm
    · by_cases e : u = t
      · subst t
        exact (hb u).2 m n (fun e => h (by rw [e]))
      exact hApart u t e m n
  obtain ⟨E,hE,_⟩ := exists_actual_reference_pants_extending_simple_cut S.Source l S.P
    (actualWPPants S.g S.n S.hs) (A ∘ s) hA (Embedding.refl _)
  have hE' (i) : E.axis i = A (s i) := hE i
  exact ⟨E,fun i => by rw [hE',s.apply_symm_apply]; rfl,
    fun u j => by rw [hE',s.apply_symm_apply]; rfl⟩

end Trinion.Stock
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Leading.Fixed
