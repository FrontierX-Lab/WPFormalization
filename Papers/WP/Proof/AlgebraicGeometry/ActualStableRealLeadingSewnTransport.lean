import Papers.WP.Proof.Local.GenuineCutModuli.OriginalCutDescriptorBetween
import Papers.WP.Proof.Local.WeilPetersson.ActualMarkedCuspGeometry
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealLeadingSewnLabels

/-! Pull a labelled cofinite cut back to the initial marked reference. -/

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

namespace Trinion.Sewn
open WP.V5.Local.Statements WP.V5.Local.BasedCarrier
open WP.V5.Local.ConformalWitness.ScreenedFiniteCap WP.Geometry.HyperbolicModel.Axial
variable {R : CofiniteSurfaceGroup} {n : ℕ} {P : PeripheralSystem R.val n}
    (l : SL2Lift (Deck R.val)) [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]

variable {T : CofiniteSurfaceGroup} {Q : PeripheralSystem T.val n}
  (k : SL2Lift (Deck T.val)) [DiscreteTopology k.group] [IsCancelSMul k.group ℍ]

theorem transport (ρ : FN.MarkedRepresentation P) (hT : FN.markedImage ρ = T.val)
    (hL : ∀ i : Fin n, ∃ b : Deck T.val,
      ρ.val.hom (P.generator i) = (b : PSL2) * (Q.generator i : PSL2) * (b : PSL2)⁻¹ ∨
      ρ.val.hom (P.generator i) = (b : PSL2) * (Q.generator i : PSL2)⁻¹ * (b : PSL2)⁻¹)
    (A : Fin r → PSLAxis T.val) (hA : IsSimpleCut T.val A) :
    ∃ (B : Fin r → PSLAxis R.val) (hB : IsSimpleCut R.val B),
      Nonempty ((data l P B hB).Isomorphism (data k Q A hA)) := by
  let f := (markedImageDeckEquiv ρ).trans (MulEquiv.subgroupCongr (congrArg Deck hT))
  obtain ⟨F,hF,hAct⟩ := ρ.property.marking
  have h₁ (x : Deck R.val) (z : ℍ) :
      F ((x : PSL2) • z) = (f x : PSL2) • F z := hAct x z
  have h₂ (d : Deck T.val) (z : ℍ) :
      F.symm ((d : PSL2) • z) = (f.symm d : PSL2) • F.symm z := by
    apply F.injective
    rw [F.apply_symm_apply,h₁,f.apply_symm_apply,F.apply_symm_apply]
  have hax (i : Fin r) : IsAxial (f.symm (A i).deck : PSL2) := by
    have h : IsAxial ((A i).deck : PSL2) :=
      ⟨(A i).axis,(A i).isometry,(A i).period,(A i).period_pos,(A i).translates⟩
    have hn : (f.symm (A i).deck : PSL2) ≠ 1 := by
      intro he
      apply axial_ne_one h
      have e : (A i).deck = 1 :=
        f.symm.injective ((Subtype.ext he).trans f.symm.map_one.symm)
      exact congrArg (fun d : Deck T.val => (d : PSL2)) e
    by_contra he
    have hp := (parabolic_iff_not_axial_of_deck R.val _ (f.symm (A i).deck).property hn).mpr he
    have hp' : IsParabolicPSL (f (f.symm (A i).deck) : PSL2) :=
      (ρ.property.typePreserving _).mpr hp
    rw [f.apply_symm_apply] at hp'
    exact (parabolic_not_axial hp') h
  obtain ⟨B,he,hB⟩ := exists_geometrically_transported_simple_axes T.val R.val A hA f.symm
    F.symm h₂ hax
  have hw (i) : (A i).deck = f (B i).deck := by rw [he,f.apply_symm_apply]
  refine ⟨B,hB,nonempty_original_native_cut_isomorphism_of_marking R.val T.val B A hB hA l k
    (actual_reference_native_finite_area R l) (actual_reference_native_finite_area T k)
    (peripheralCuspClassEquiv R.val l P) (peripheralCuspClassEquiv T.val k Q)
    f hw R.property.2 F hF h₁ (fun j => signed_cusp l k f j ?_)⟩
  obtain ⟨b,hb|hb⟩ := hL j
  · exact ⟨b,Or.inl (Subtype.ext hb)⟩
  exact ⟨b,Or.inr (Subtype.ext hb)⟩

end Trinion.Sewn
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Leading.Fixed
