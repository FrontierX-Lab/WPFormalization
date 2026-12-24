import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointPhysicalExitOrientation

/-! Labelled pants on the reference surface, including when both ends are cusps. -/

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


variable {i j : Fin S.n}

open MulAction

theorem Ends.represent (h : Ends S i j w) (U : NeckCut S 1 w)
    (hw : w' ∈ MulAction.orbit S.G w) :
    ∃ a b : Deck Γ, label a b = w' ∧ IsConj U.a a ∧
      pslConjugateOrInverse (S.P.generator i) a ∧
      pslConjugateOrInverse (S.P.generator j) b := by
  obtain ⟨u,rfl⟩ := hw
  let _ := S.M.inner_normal
  have hs : Surjective (mappingClassOf S.P S.M) := QuotientGroup.mk'_surjective S.M.inner
  obtain ⟨f,rfl⟩ := hs u
  have ha := preserved U.a ⟨i,h.root U⟩ f
  have hb := preserved U.b ⟨j,h.other U⟩ f
  refine ⟨f.val U.a,f.val U.b,?_,ha,?_,?_⟩
  · exact congrArg (fun t : S.Words => mappingClassOf S.P S.M f • t) U.names
  · obtain ⟨d,hd⟩ := isConj_iff.mp ha
    exact pslConjugateOrInverse_equivalence.trans (h.root U) ⟨d,Or.inl hd.symm⟩
  obtain ⟨d,hd⟩ := isConj_iff.mp hb
  exact pslConjugateOrInverse_equivalence.trans (h.other U) ⟨d,Or.inl hd.symm⟩

open scoped ENNReal
theorem sum_orbit (w : S.Words) (f : ℝ × ℝ → ℝ≥0∞) (x : S.X) :
    wordSeries w f x = ∑' u : MulAction.orbit S.G w, f (readWords x u.val) := by
  rw [← (orbitEquivQuotientStabilizer S.G w).symm.tsum_eq]
  symm
  apply tsum_congr
  intro c
  rw [readWords_move,← orbitEquivQuotientStabilizer_symm_apply,QuotientGroup.out_eq']

end Trinion
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Leading.Fixed
