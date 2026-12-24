import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealLeadingChamberRecursion

/-! The three peripheral or axial words fix a common lifted chamber in the dual tree. -/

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
variable {S : Fixed} {r d : ℕ} {w : S.Words} {a : Fin r → PSLAxis S.Source.val}


namespace Trinion

local notation "Γ" => S.Source.val

variable {L : Fin d → PSLAxis S.Source.val}

def Controlled (L : Fin d → PSLAxis Γ) (x : Deck Γ) : Prop :=
  IsParabolicPSL (x : PSL2) ∨ ∃ e, pslConjugateOrInverse x (L e).deck

theorem Controlled.fixed {x : Deck Γ} (h : Controlled (S := S) L x) (hs : IsSimpleCut Γ L) :
    ∃ v : Vertex Γ L, x • v = v := by
  rcases h with hp|⟨e,he⟩
  · exact (parabolic_fixes_unique_native_component Γ L hs x hp).exists
  obtain ⟨d,hd⟩ := (@pslConjugateOrInverse_equivalence Γ).symm he
  let W := orderedLiftedWall Γ L e d
  obtain ⟨v,_,_,_,_,hv,_⟩ := wall_two_chambers Γ L hs W
  refine ⟨v,wallStabilizer_fixes_chamber Γ L hs W x ?_ v hv⟩
  have hu := primitive_lift_generator_mem_wallStabilizer Γ L W e d rfl
  rcases hd with rfl|rfl
  · exact hu
  simpa [mul_assoc] using (wallStabilizer Γ L W).inv_mem hu

theorem common (hs : IsSimpleCut Γ L) {x y : Deck Γ}
    (hx : Controlled (S := S) L x) (hy : Controlled (S := S) L y)
    (hp : Controlled (S := S) L (y * x)) :
    ∃ v : Vertex Γ L, x • v = v ∧ y • v = v := by
  obtain ⟨p,hp⟩ := hp.fixed hs
  obtain ⟨q,hq⟩ := hx.fixed hs
  obtain ⟨t,ht⟩ := hy.fixed hs
  let T := dualGraph Γ L
  let M : Deck Γ → (T ≃g T) := fun g =>
    ⟨componentAction Γ L g,native_dualGraph_adj_equivariant Γ L g _ _⟩
  rw [mul_smul] at hp
  obtain ⟨v,hv,hu⟩ := TreeActions.fixed_sets_meet_of_product_fixes T
    (native_dualGraph_isTree Γ L hs) (M y) (M x) (p := t) (q := q) (x := p) ht hq hp
  exact ⟨v,hu,hv⟩

end Trinion
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Leading.Fixed
