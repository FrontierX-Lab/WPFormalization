import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealLeadingChamber

/-! Recover each star from a trinion basis in a true chamber. -/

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

open FreeGroup (of)

local notation "Γ" => S.Source.val
variable {K : NeckCut S r w}

open WP.V5.Local.BasedCarrier
variable {w' : S.Words} {K' : NeckCut S r w'}

open WP.Geometry.HyperbolicGaps.Normal OrderTrace
open WP.V5.Local.Statements

variable (hS : ∀ i, 0 < S.L i) (hd : 0 < pantsDimension S.g S.n)
    (i : Fin S.n) (σ : S.Reps)
local notation "D" => census hS hd i σ

theorem Chamber.exits (e : (D).Edge) {K : NeckCut S 1 ((D).edgeCode e)}
    (P : Chamber K) (h : Chamber.Small K i) :
    Star.Contacts K.extend.D i (fun j : Fin 2 => if j = 0 then i else (D).destination e) where
  distinct := by
    intro j k
    fin_cases j <;> fin_cases k <;> simp [(D).other e,Ne.symm ((D).other e)]
  cusp j := by
    split
    · rfl
    exact P.old (edge_root hS hd i σ e K) (second_label hS hd i σ e K)
  incident := P.incident (edge_root hS hd i σ e K)
  total := rfl
  bound := h

theorem Chamber.returns (e : (D).Bend) {K : NeckCut S 2 ((D).bendCode e)}
    (P : Chamber K) (h : Chamber.Small K i) :
    Star.Contacts K.extend.D i (fun _ : Fin 1 => i) where
  distinct := fun a b _ => Subsingleton.elim a b
  cusp _ := rfl
  incident := P.incident (bend_root hS hd i σ e K)
  total := rfl
  bound := h

end Trinion
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Leading.Fixed
