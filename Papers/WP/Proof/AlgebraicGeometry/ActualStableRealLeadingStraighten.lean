import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealLeadingAuxCut

/-! An aligned chamber basis recovers both based words by one conjugator. -/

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

open WP.V5.Local.BorderedWP.TraceCoordinates WP.V5.Spectral.Classical

local notation "Γ" => S.Source.val
variable {K : NeckCut S r w} {D : MulticurveCutData S.n r} {i : Fin S.n}

namespace Planted

variable (P : Planted K)

open WP.V5.Local.BasedCarrier WP.Geometry.HyperbolicGaps.Normal OrderTrace

theorem straighten (C : Star S.g i K.extend.D) (hv : Based K)
    (ht : IsConj P.root K.a) (ha : pslConjugateOrInverse (S.P.generator i) K.a)
    (hb : labelled S.P K.b ∨ ∃ e, pslConjugateOrInverse (K.axis e).deck K.b)
    (hc : ∃ e, pslConjugateOrInverse (K.axis e).deck (K.b * K.a)) :
    label P.root P.secondWord = w := by
  let F := P.face C
  have eq := @pslConjugateOrInverse_equivalence Γ
  have hp : IsParabolicPSL (P.root : PSL2) := cusp _ ⟨i,eq.trans ha P.first⟩
  have hq : F.unique P.secondWord := by
    rcases hb with ⟨j,hj⟩|⟨e,he⟩
    · exact F.parabolic _ (cusp _ ⟨j,eq.trans hj P.second⟩) F.fixed_b
    exact F.axial e (eq.trans he P.second) F.fixed_b
  obtain ⟨e,he⟩ := hc
  have hR : F.unique (P.secondWord * P.root) :=
    F.axial e (eq.trans he P.both) (by
      change (P.aux.b * P.aux.a) • F.v = F.v
      rw [mul_smul,F.fixed_a,F.fixed_b])
  obtain ⟨d,hd⟩ := isConj_iff.mp ht
  obtain ⟨v,hva,hvb⟩ := hv
  have hV : P.root • (d⁻¹ • v) = d⁻¹ • v := by
    rw [← mul_smul,show P.root * d⁻¹ = d⁻¹ * K.a by rw [← hd]; group,mul_smul,hva]
  obtain ⟨_,_,hu⟩ := parabolic_fixes_unique_native_component Γ K.axis K.simple P.root hp
  have hD : d⁻¹ • v = P.v := (hu _ hV).trans (hu _ F.fixed_a).symm
  let y := d⁻¹ * K.b * d
  have hy : y • P.v = P.v := by
    rw [← hD]
    dsimp [y]
    rw [mul_smul,smul_inv_smul,mul_smul,hvb]
  have hx : P.root = d⁻¹ * K.a * d := by rw [← hd]; group
  have hab : pslConjugateOrInverse P.secondWord y :=
    eq.trans (eq.symm P.second) ⟨d⁻¹,Or.inl (by rw [inv_inv])⟩
  have hac : pslConjugateOrInverse (P.secondWord * P.root) (y * P.root) := by
    refine eq.trans (eq.symm P.both) ⟨d⁻¹,Or.inl ?_⟩
    unfold y
    rw [hx]
    group
  have hh : label P.root y = label P.root P.secondWord :=
    F.recover F.fixed_a hy (F.parabolic _ hp F.fixed_a) hq hR (IsConj.refl _) hab hac
  refine hh.symm.trans (Eq.trans ?_ K.names)
  symm
  exact label_eq.mpr ⟨d⁻¹,by rw [inv_inv,hx],by rw [inv_inv]⟩

end Planted
end Trinion
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Leading.Fixed
