import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealNormalShortInner
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealNormalBasedNegative
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealLeadingEdgeCut
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointPhysicalSameLength

/-! Recover a residual gap from the ordered axes of any simple two-waist cut. -/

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


theorem no_cusp {y : Deck Γ} (A : PSLAxis Γ) (hy : pslConjugateOrInverse y A.deck) :
    ¬ labelled S.P y := by
  rintro ⟨j,hj⟩
  have h := cusp (S := S) A.deck ⟨j,(@pslConjugateOrInverse_equivalence Γ).trans hj hy⟩
  exact parabolic_not_axial h ⟨A.axis,A.isometry,A.period,A.period_pos,A.translates⟩

set_option maxHeartbeats 980000 in
-- Realize both lengths in a single chart and transfer the based code to the given metric.
theorem waist_cut (K : NeckCut S 2 w) (hx : pslConjugateOrInverse (S.P.generator i) K.a) :
    ∃ (e : (D).Bend) (J : NeckCut S 2 ((D).bendCode e)), J.extend.D = K.extend.D := by
  obtain ⟨τ,h₁,h₂⟩ := same_length K Short.waist Short.waist_pos
  let U := census hS hd i τ
  obtain ⟨a,b,ha,hb,hc⟩ := U.based_negative K.b hx
  have eq := @pslConjugateOrInverse_equivalence Γ
  have h₃ : pslConjugateOrInverse b (K.axis 0).deck :=
    eq.trans (eq.symm hb) (by simpa using K.neck 0)
  have h₄ : pslConjugateOrInverse (b * a) (K.axis 1).deck :=
    eq.trans (eq.symm hc) (by simpa using K.neck 1)
  have ht := Short.inner τ (Fixed.lift τ) hS U.base U.interior _ ha
    ((markedPhysicalLength_eq_of_signed_conjugate τ.val hb).trans h₁)
    ((markedPhysicalLength_eq_of_signed_conjugate τ.val hc).trans h₂)
    (no_cusp (S := S) _ h₃) (no_cusp (S := S) _ h₄)
  obtain ⟨e,he⟩ := U.bend_transfer D S.F (U.bend_mem ht)
  have hn (j : Fin 2) :
      pslConjugateOrInverse (if 1 < (2 : ℕ) ∧ j.val = 0 then b else b * a) (K.axis j).deck := by
    fin_cases j
    · exact h₃
    exact h₄
  exact ⟨e,⟨a,b,he.symm,K.axis,K.simple,hn⟩,rfl⟩

end Trinion
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Leading.Fixed
