import Papers.WP.Proof.Local.GenuineCutModuli.OriginalCutDescriptorBetween
import Papers.WP.Proof.Geometry.ActualFinitePrimitive.Finite
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealLeadingRootMeridian

/-! The based pair determines its complete ordered native graph up to isomorphism. -/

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

variable (l : SL2Lift (Deck S.Source.val)) [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]

theorem native_eq (a b : Fin r → PSLAxis Γ)
    (h : ∀ i, pslConjugateOrInverse (a i).deck (b i).deck) :
    prescribedNativeTuple Γ l a = prescribedNativeTuple Γ l b := by
  funext i
  apply WP.V5.Stage1.FinitePrimitive.primitive_trace_injective l.group
  apply image_injective.mpr (WP.V5.Task2.CriticalMoving.Joint.liftHomeomorph Γ l).injective
  rw [prescribedNativeTuple_trace,prescribedNativeTuple_trace]
  exact (pslAxisTrace_eq_of_conjugateOrInverse _ _ (h i)).symm

theorem orbit_words (u : S.G) (h : u • w = w') :
    ∃ f : S.M.geometricAut,
      ∀ i, pslConjugateOrInverse (K'.axis i).deck (f.val (K.axis i).deck) := by
  obtain ⟨f,_,ha,hb⟩ := OrderTrace.lift_pair S.M (show
    u • label K.a K.b = label K'.a K'.b from by rw [K.names,K'.names,h])
  refine ⟨f,fun i => ?_⟩
  have hh := signed_move (S := S) f.val (K.neck i)
  simp only [apply_ite f.val,map_mul,hb,ha] at hh
  have hr := @pslConjugateOrInverse_equivalence S.Source.val
  exact hr.trans (hr.symm (K'.neck i)) hh

theorem orbit_graph (u : S.G) (h : u • w = w') :
    Nonempty ((K.data l).Isomorphism (K'.data l)) := by
  obtain ⟨f,hf⟩ := orbit_words (K := K) (K' := K') u h
  obtain ⟨hp,F,hF,hG⟩ := ((S.M.geometric_mem _).mp f.property)
  obtain ⟨b,hb,hs⟩ := exists_geometrically_transported_simple_axes Γ Γ K.axis K.simple f.val F hG
    (fun i => axial_signed (S := S) (K'.axis i) (hf i))
  have he := native_eq (S := S) l K'.axis b (fun i => by rw [hb]; exact hf i)
  let β := peripheralCuspClassEquiv Γ l S.P
  let area := actual_reference_native_finite_area S.Source l
  have hi := nonempty_original_native_cut_isomorphism_of_marking Γ Γ K.axis b K.simple hs
    l l area area β β f.val hb S.Source.property.2 F hF hG (fun j => by
      obtain ⟨d,hd⟩ := hp j
      let p := peripheralPrimitive Γ l S.P j
      have hh : l.equivalence p.val = S.P.generator j := l.equivalence.apply_symm_apply _
      exact ⟨p,p,d,rfl,rfl,by rw [hh]; exact S.P.parabolic j,by rw [hh,hd]⟩)
  simpa only [NeckCut.data,← he] using hi

end Trinion

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Leading.Fixed
