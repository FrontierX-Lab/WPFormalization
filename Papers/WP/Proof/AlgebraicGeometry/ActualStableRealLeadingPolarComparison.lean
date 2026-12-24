import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealLeadingPolar

/-! Separate the child chart comparison from the existence and orientation of the geometric cuts. -/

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

def Compares (S : Fixed) : Prop :=
  (∀ {w : S.Words} (K : NeckCut S 1 w) (u : ∀ P, (K.selected P).Supported)
    (j : Fin S.n) (U : Enumeration K.extend.D 1),
    U.index U.root = K.extend.D.cuspVertex j → ∃ P : K.Completion,
      Matched K ((K.selected P).outer (exists_chart P.val).some) rfl
        (fun G => (K.selected P).outerRim G (u P)) (fun _ => funext (K.selected_axis P)) U) ∧
  (∀ {w : S.Words} (K : NeckCut S 2 w) (u : ∀ P, (K.selected P).Supported)
    (j : Fin S.n) {m : ℕ} (U : Enumeration K.extend.D m),
    U.index U.root = K.extend.D.cuspVertex j → ∃ P : K.Completion,
      Matched K ((K.selected P).inner (exists_chart P.val).some) rfl
        (fun G => (K.selected P).innerRim G (u P)) (fun _ => funext (K.selected_axis P)) U)

variable {L : List ℝ} (B : BoundaryList S i L)

theorem match_exit (h : Compares S) (e : (D).Edge) (K : NeckCut S 1 ((D).edgeCode e))
    (j : Other L) (hj : (D).destination e = (B.get j).val) :
    ∃ U, ExitMatch hS hd i σ B e U j hj := by
  have ha := edge_root hS hd i σ e K
  have hb := second_label hS hd i σ e K
  obtain ⟨T⟩ := (based_at K ha (Or.inl (cusp _ ⟨_,hb⟩)) (by decide)).polar
  have hx := exit_labels hS hd i σ B e T.cut j hj
  obtain ⟨P,hP⟩ := h.1 T.cut T.supported i hx.choose hx.choose_spec.root
  exact ⟨T.cut,P,T.supported P,hP⟩

theorem match_return (h : Compares S) (e : (D).Bend) (K : NeckCut S 2 ((D).bendCode e)) :
    ∃ U, cutKind hS hd i σ B e U = cutKind hS hd i σ B e K ∧ ReturnMatch hS hd i σ B e U := by
  have ha := bend_root hS hd i σ e K
  obtain ⟨T⟩ := (based_at K ha (Or.inr (by decide)) (by decide)).polar
  have hx := (return_labels hS hd i σ B e T.cut).choose_spec
  obtain ⟨P,hP⟩ := h.2 T.cut T.supported i hx.choose hx.choose_spec.root
  exact ⟨T.cut,type_independent hS hd i σ B e T.cut K,P,T.supported P,hP⟩

end Trinion
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Leading.Fixed
