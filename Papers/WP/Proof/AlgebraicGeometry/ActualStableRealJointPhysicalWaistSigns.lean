import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointPhysicalWaistSides

/-! Classify the local waist words by the two sides of the trinion. -/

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



variable {v : Vertex S.Source.val K.axis}
    (B : FreeGroup Bool ≃* CutTree.componentStabilizer S.Source.val K.axis v)


theorem signSide {u t s : FreeGroup Bool} (p q : Deck Γ) (hpq : q⁻¹ • v = p⁻¹ • v)
    (hp : (B s).val = p * (B u).val * p⁻¹ ∨ (B s).val = p * (B u).val⁻¹ * p⁻¹)
    (hq : (B t).val = q * (B u).val * q⁻¹ ∨ (B t).val = q * (B u).val⁻¹ * q⁻¹) :
    signClass s t := by
  apply signWitness B (q * p⁻¹) (by rw [mul_smul,← hpq,smul_inv_smul])
  rcases hp with h|h <;> rcases hq with k|k
  · left; rw [h,k]; group
  · right; rw [h,k]; group
  · right; rw [h,k]; group
  left; rw [h,k]; group

theorem localWaist {t : FreeGroup Bool}
    (h : pslConjugateOrInverse (K.axis 0).deck (B (of false)).val)
    (hs : pslConjugateOrInverse (K.axis 0).deck (B (of false * of true)).val)
    (ht : pslConjugateOrInverse (K.axis 0).deck (B t).val) :
    signClass (of false) t ∨ signClass (of false * of true) t := by
  have E := @pslConjugateOrInverse_equivalence Γ
  obtain ⟨p,hp⟩ := E.trans (E.symm h) hs
  obtain ⟨q,hq⟩ := E.trans (E.symm h) ht
  have hn : v ≠ p⁻¹ • v := by
    intro he
    have h' := signDegree (signWitness B p (eq_inv_smul_iff.mp he) hp)
    norm_num [Trinion.degree] at h'
  have hv : (B (of false)).val • v = v :=
    (mem_componentStabilizer_iff _ _ _ _).mp (B (of false)).property
  rcases axial_pair (K := K) h hv (incident_at B p hp) (incident_at B q hq) hn with he|he
  · exact Or.inl (signWitness B q (eq_inv_smul_iff.mp he.symm) hq)
  exact Or.inr (signSide B p q he hp hq)

theorem notSameSide {x y z : FreeGroup Bool} (hx : IsConj (of true) x)
    (hy : signClass z y) (hz : signClass z (y * x)) : False := by
  have h := signDegree hy
  have k := signDegree hz
  rw [map_mul,← degree_conj hx] at k
  change (Trinion.degree y).toAdd + (Trinion.degree (of true)).toAdd =
      (Trinion.degree z).toAdd ∨
    (Trinion.degree y).toAdd + (Trinion.degree (of true)).toAdd =
      -(Trinion.degree z).toAdd at k
  have he : (Trinion.degree (of true)).toAdd = 1 := by simp [Trinion.degree]
  omega

theorem signInv {x y : FreeGroup Bool} (h : signClass x y) : signClass x y⁻¹ := by
  rcases h with h|h <;> obtain ⟨a,ha⟩ := isConj_iff.mp h
  · right
    exact isConj_iff.mpr ⟨a,by rw [← ha]; group⟩
  left
  exact isConj_iff.mpr ⟨a,by rw [← ha]; group⟩

theorem switchSide {x y z : FreeGroup Bool} (h : signClass z (y * x)) :
    signClass z (y⁻¹ * x⁻¹) := by
  have hf : IsConj (y * x)⁻¹ (y⁻¹ * x⁻¹) :=
    isConj_iff.mpr ⟨x,by group⟩
  exact (signInv h).imp (fun h' => h'.trans hf) (fun h' => h'.trans hf)


end Trinion.Single
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Leading.Fixed
