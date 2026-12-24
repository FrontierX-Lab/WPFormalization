import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointPhysicalWaistClass

/-! Effects of regluing on positive cusps and the orientation of a seam. -/

noncomputable section
set_option autoImplicit false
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

namespace Trinion.Single

open FreeGroup (of)

local notation "Γ" => Subtype.val (Fixed.Source S)
variable (K : NeckCut S 1 w)

open WP.V5.Local.BasedCarrier
variable {w' : S.Words} {K' : NeckCut S r w'}

open WP.Geometry.HyperbolicGaps.Normal OrderTrace
open WP.V5.Local.Statements


variable (hr : pantsDimension S.g S.n = 1) (hn : S.n = 1)
variable (l : SL2Lift (Deck S.Source.val)) [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]

open WP.V5.Local.WordMinimum WP.Geometry.HyperbolicModel.FiniteCut.OppositeRegluing
open WP.V5.Task2.CriticalMoving.Joint (lift_action)
local notation "Δ" => SL2Lift.group l
local notation "β" => peripheralCuspClassEquiv Γ l (Fixed.P S)

theorem mark_cusps
    (F : ℍ ≃ₜ ℍ) (N : Δ ≃* Δ) (hF : IsotopicToIdentity F)
    (hAct : ∀ (d : Δ) (z : ℍ), F (d • z) = N d • F z)
    (hCusp : ∀ j : Fin S.n, ∃ d : Δ,
      N (positiveCuspPrimitive Δ (β j)) = d*positiveCuspPrimitive Δ (β j)*d⁻¹) :
    GeometricMarkingChange S.P (l.equivalence.symm.trans (N.trans l.equivalence)) := by
  let T := l.equivalence
  have hC (j : Fin S.n) : ∃ d : Δ,
      N (T.symm ((S.P).generator j)) = d*(T.symm ((S.P).generator j))*d⁻¹ := by
    let p := peripheralPrimitive Γ l S.P j
    let q := cuspClassPrimitive Δ (β j)
    let qPlus := positiveCuspPrimitive Δ (β j)
    have hRel : Quotient.mk (parabolicCuspSetoid Δ) p = Quotient.mk (parabolicCuspSetoid Δ) q :=
      (Quotient.out_eq (β j)).symm
    have hRep : ∃ d : Δ, qPlus = d*q.val*d⁻¹ ∨ qPlus = d*q.val⁻¹*d⁻¹ := by
      refine ⟨1,?_⟩
      by_cases hp : 0 < cuspClassShift Δ (β j)
      · exact Or.inl (by simp [qPlus,positiveCuspPrimitive,positiveParabolicGenerator,q,hp])
      · exact Or.inr (by simp [qPlus,positiveCuspPrimitive,positiveParabolicGenerator,q,hp])
    have hPos : ∃ d : Δ, N qPlus = d*(if false then qPlus⁻¹ else qPlus)*d⁻¹ := hCusp j
    have hQ := conjugacy_reversal_independent_of_representative N q.val qPlus false hRep hPos
    have hP := conjugacy_reversal_independent_of_representative N p.val q.val false
      ((parabolicCuspClass_eq_iff Δ p q).mp hRel) hQ
    exact hP
  refine ⟨fun j => ?_,F,hF,fun d z => ?_⟩
  · obtain ⟨d,hd⟩ := hC j
    refine ⟨T d,?_⟩
    change T (N (T.symm ((S.P).generator j))) = _
    rw [hd,map_mul,map_mul,map_inv,T.apply_symm_apply]
  · let c := T.symm d
    have hA := lift_action Γ l c z
    have hB := lift_action Γ l (N c) (F z)
    change F ((d : PSL2) • z) = (T (N c) : PSL2) • F z
    rw [hB]
    change F ((d : PSL2) • z) = N c • F z
    rw [← hAct c]
    apply congrArg F
    rw [show d = l.equivalence c from (T.apply_symm_apply d).symm]
    exact hA


omit [DiscreteTopology l.group] in
theorem axis_flip (a : PSLAxis Γ) (N : Δ ≃* Δ)
    (hActAxis : let u := Classes.representative Δ (Classes.classOf Δ (nativePrimitiveAxis Γ l a))
      ∃ d : Δ, N ((deckEquiv Δ).symm u.deck) = d * ((deckEquiv Δ).symm u.deck)⁻¹ * d⁻¹) :
    ∃ d : Deck Γ, (l.equivalence.symm.trans (N.trans l.equivalence)) a.deck =
      d * a.deck⁻¹ * d⁻¹ := by
  let p := nativePrimitiveAxis Γ l a
  let u := Classes.representative Δ (Classes.classOf Δ p)
  have hClass : Classes.classOf Δ p = Classes.classOf Δ u := (Classes.class_representative Δ _).symm
  have hRel := (Classes.class_eq_iff Δ p u).mp hClass
  have hChoice : ∃ d : Δ, (deckEquiv Δ).symm u.deck = d*((deckEquiv Δ).symm p.deck)*d⁻¹ ∨
      (deckEquiv Δ).symm u.deck = d*((deckEquiv Δ).symm p.deck)⁻¹*d⁻¹ := by
    obtain ⟨d,h | h⟩ := hRel
    · exact ⟨(deckEquiv Δ).symm d,Or.inl (by
        simpa only [map_mul,map_inv] using congrArg (deckEquiv Δ).symm h)⟩
    exact ⟨(deckEquiv Δ).symm d,Or.inr (by
        simpa only [map_mul,map_inv] using congrArg (deckEquiv Δ).symm h)⟩
  obtain ⟨d,hd⟩ := conjugacy_reversal_independent_of_representative N
    ((deckEquiv Δ).symm p.deck) ((deckEquiv Δ).symm u.deck) true hChoice hActAxis
  have hRaw : (deckEquiv Δ).symm p.deck = l.equivalence.symm a.deck :=
    (deckEquiv Δ).symm_apply_apply _
  refine ⟨l.equivalence d,?_⟩
  change l.equivalence (N (l.equivalence.symm a.deck)) = _
  rw [hRaw] at hd
  simpa only [ite_true,map_mul,map_inv,MulEquiv.apply_symm_apply] using congrArg l.equivalence hd


end Trinion.Single
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Leading.Fixed
