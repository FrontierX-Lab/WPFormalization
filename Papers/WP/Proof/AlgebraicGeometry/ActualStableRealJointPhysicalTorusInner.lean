import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointPhysicalTorusBasis

/-! A marking fixing the return acts by conjugation on every chamber. -/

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


variable (P : Planted K)

include hr hn l in
theorem all_inner (f : S.M.geometricAut)
    (h : mappingClassOf S.P S.M f • label P.root P.secondWord = label P.root P.secondWord)
    (v : Vertex Γ K.axis) :
    ∃ d : Deck Γ, ∀ z : Deck Γ, z • v = v → f.val z = d * z * d⁻¹ := by
  obtain ⟨b,hb⟩ := pair_inner K P f h
  obtain ⟨d,rfl⟩ := unique_vertex K hr hn l P.v v
  refine ⟨f.val d * b * d⁻¹,fun z hz => ?_⟩
  have he : (d⁻¹ * z * d) • P.v = P.v := by
    rw [mul_smul,mul_smul,hz,inv_smul_smul]
  have eq := hb _ he
  rw [map_mul,map_mul,map_inv] at eq
  calc
    f.val z = f.val d * ((f.val d)⁻¹ * f.val z * f.val d) * (f.val d)⁻¹ := by group
    _ = _ := by rw [eq]; group

include hr hn l in
theorem aligned_pair (i : Fin S.n) (ha : pslConjugateOrInverse (S.P.generator i) K.a)
    (hb : pslConjugateOrInverse (K.axis 0).deck K.b) :
    ∃ Q : Planted K, ∀ u : S.G, u • w = w →
      u • label Q.root Q.secondWord = label Q.root Q.secondWord := by
  obtain ⟨T⟩ := three K hr hn l i ha hb
  obtain ⟨Q₀⟩ := anchor_plant l K i T
  obtain ⟨Q,hQ⟩ := Q₀.aligned
  have E := @pslConjugateOrInverse_equivalence Γ
  have hu := cusp (S := S) Q.root ⟨i,E.trans ha Q.first⟩
  have hc : pslConjugateOrInverse (K.b * K.a) (K.axis 0).deck := by simpa using K.neck 0
  have hv : Based K := common K.simple (Or.inl (cusp _ ⟨i,ha⟩))
    (Or.inr ⟨0,E.symm hb⟩) (Or.inr ⟨0,hc⟩)
  have hp := basedLabels Q hb hu hQ hb (E.symm hc) hv
  rw [K.names] at hp
  refine ⟨Q,fun u h => ?_⟩
  rcases hp with hh|hh
  · rw [← hh,h]
  rw [← hh,← flip_move S.M,h]


end Trinion.Single
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Leading.Fixed
