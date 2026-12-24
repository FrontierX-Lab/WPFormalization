import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointPhysicalWaistPairs

/-! Align by the cusp and recognize the two based pairs over the same torus waist. -/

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
variable {K : NeckCut S 1 w}

open WP.V5.Local.BasedCarrier
variable {w' : S.Words} {K' : NeckCut S r w'}

open WP.Geometry.HyperbolicGaps.Normal OrderTrace
open WP.V5.Local.Statements




variable (P : Planted K)

theorem basedLabels {x y : Deck Γ}
    (h : pslConjugateOrInverse (K.axis 0).deck K.b)
    (hu : IsParabolicPSL (P.root : PSL2)) (hx : IsConj P.root x)
    (hy : pslConjugateOrInverse (K.axis 0).deck y)
    (hz : pslConjugateOrInverse (K.axis 0).deck (y * x))
    (hv : ∃ v : Vertex Γ K.axis, x • v = v ∧ y • v = v) :
    label x y = label P.root P.secondWord ∨ flipPair (label x y) = label P.root P.secondWord := by
  obtain ⟨d,hd⟩ := isConj_iff.mp hx
  obtain ⟨v,hva,hvb⟩ := hv
  have hV : P.root • (d⁻¹ • v) = d⁻¹ • v := by
    rw [← mul_smul,show P.root * d⁻¹ = d⁻¹ * x by rw [← hd]; group,mul_smul,hva]
  obtain ⟨_,_,h₀⟩ := parabolic_fixes_unique_native_component Γ K.axis K.simple P.root hu
  have hf : P.root • P.v = P.v :=
    (mem_componentStabilizer_iff _ _ _ _).mp (P.B (of true)).property
  have hD : d⁻¹ • v = P.v := (h₀ _ hV).trans (h₀ _ hf).symm
  let z := d⁻¹ * y * d
  have hZ : z • P.v = P.v := by
    rw [← hD]
    dsimp [z]
    rw [mul_smul,smul_inv_smul,mul_smul,hvb]
  let t := P.B.symm ⟨z,(mem_componentStabilizer_iff _ _ _ _).mpr hZ⟩
  have ht : (P.B t).val = z := by simp [t]
  have E := @pslConjugateOrInverse_equivalence Γ
  have h₁ := E.trans h P.second
  have h₂ := E.trans (E.symm (show pslConjugateOrInverse (K.b * K.a) (K.axis 0).deck by
    simpa using K.neck 0)) P.third
  have hh : pslConjugateOrInverse (K.axis 0).deck (P.B t).val := by
    rw [ht]
    exact E.trans hy ⟨d⁻¹,Or.inl (by rw [inv_inv])⟩
  have hyx : pslConjugateOrInverse (K.axis 0).deck (P.B (t * of true)).val := by
    rw [map_mul,Subgroup.coe_mul,ht]
    refine E.trans hz ⟨d⁻¹,Or.inl ?_⟩
    change z * P.root = _
    unfold z
    rw [← hd]
    group
  have he : label x y = label P.root (P.B t).val := by
    rw [ht,label_eq]
    exact ⟨d⁻¹,by rw [← hd]; group,by rw [inv_inv]⟩
  rw [he]
  exact localLabels P.B h₁ h₂ (IsConj.refl _) hh hyx


end Trinion.Single
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Leading.Fixed
