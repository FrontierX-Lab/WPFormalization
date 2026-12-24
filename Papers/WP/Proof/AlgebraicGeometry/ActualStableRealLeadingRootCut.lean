import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealLeadingFullRoot

/-! Every simple cut encoded by a signed gap has a genus zero three-ended root. -/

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

theorem edge_small (e : (D).Edge) (K : NeckCut S 1 ((D).edgeCode e)) :
    Chamber.Small K i := by
  let R := S.Source
  let l := classicalLift (Deck R.val) R.val.property.2
  let _ : DiscreteTopology l.group := classicalLift_discrete (Deck R.val) R.val.property.2
  let _ : IsCancelSMul l.group ℍ := classicalLift_free (Deck R.val) R.val.property.2
  obtain ⟨P,hP⟩ := K.extends_axes l
  have hh := second_label hS hd i σ e K
  have h := (D).other e
  exact Full.small ⟨P⟩ l K (K.inclusion l) hP i (edge_root hS hd i σ e K)
    (Or.inl (cusp K.b ⟨_,hh⟩)) (by decide)
    (fun t : Fin 2 => if t = 0 then i else (D).destination e)
    (by intro j k; fin_cases j <;> fin_cases k <;> simp [h,h.symm])
    rfl (by intro j; split <;> first | exact Or.inl rfl | exact Or.inr hh)

theorem bend_small (e : (D).Bend) (K : NeckCut S 2 ((D).bendCode e)) :
    Chamber.Small K i := by
  let R := S.Source
  let l := classicalLift (Deck R.val) R.val.property.2
  let _ : DiscreteTopology l.group := classicalLift_discrete (Deck R.val) R.val.property.2
  let _ : IsCancelSMul l.group ℍ := classicalLift_free (Deck R.val) R.val.property.2
  obtain ⟨P,hP⟩ := K.extends_axes l
  exact Full.small ⟨P⟩ l K (K.inclusion l) hP i (bend_root hS hd i σ e K)
    (Or.inr (by decide)) (by decide)
    (fun _ : Fin 1 => i) (fun a b _ => Subsingleton.elim a b) rfl (fun _ => Or.inl rfl)

end Trinion
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Leading.Fixed
