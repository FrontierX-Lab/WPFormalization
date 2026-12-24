import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealLeadingRootChamber

/-! Recover the ordered oriented neck stabilizer exactly from the based root label. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Leading

open WP.External MeasureTheory WP.V5.GenuineChildCut Filter
open scoped _root_.Topology
variable {g n : ℕ}
open Real
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.WPSource
open WP.V5.BoundaryRelabelProposal
open scoped ENNReal
open Function Set

open WP.Geometry.HyperbolicGaps.Normal WP.V5.Stage1.CoherentLift
namespace Fixed
open WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.Statements

open scoped UpperHalfPlane
variable {S : Fixed}

variable {E : Type} [MeasurableSpace E] {μ : Measure E} {r : ℕ}



open WP.V5.Local.BorderedSource

open WP.Geometry.HyperbolicGaps.Normal.BasedPair
variable {w : S.Words}


open WP.V5.Local.CutTree BorderedWP.TraceCoordinates

local notation "H" => MulAction.stabilizer S.G w
local notation "T" a:max => referenceOrderedOrientedStabilizer S.M a

theorem RootChamber.fixes {a : Fin r → PSLAxis S.Source.val} (C : RootChamber S w a)
    (k : T a) : k.val.val ∈ H := by
  obtain ⟨f,hf,hw⟩ := exists_original_oriented_cut_based_representative S.P S.M a k
  obtain ⟨E⟩ := OriginalOrientedBasedCutTransport.exists_of_geometric (a := a)
    S.P C.simple C.first S.Source.property.2 f.val ((S.M.geometric_mem _).mp f.property) hw
  obtain ⟨b,hb⟩ := C.inner f E
  obtain ⟨x,y,h⟩ := C.based
  rw [MulAction.mem_stabilizer_iff,← hf,← h,smul_label,eq_comm,label_eq]
  exact ⟨b,hb x,hb y⟩

namespace NeckCut

variable (K : NeckCut S r w)

theorem oriented (u : H) : ∃ k : T K.axis, k.val.val = u.val := by
  have hw : u.val • label K.a K.b = label K.a K.b := by
    rw [K.names]
    exact MulAction.mem_stabilizer_iff.mp u.property
  obtain ⟨f,hf,h₁,h₂⟩ := OrderTrace.lift_pair S.M hw
  have hh : ∀ i, ∃ d, f.val (K.axis i).deck = d * (K.axis i).deck * d⁻¹ := by
    intro i
    let a := if 1 < r ∧ i.val = 0 then K.b else K.b * K.a
    have ha : f.val a = a := by simp only [a,apply_ite f.val,map_mul,h₁,h₂]
    obtain ⟨d,h|h⟩ : pslConjugateOrInverse a (K.axis i).deck := K.neck i
    · exact ⟨f.val d * d⁻¹,by rw [h,map_mul,map_mul,map_inv,ha]; group⟩
    exact ⟨f.val d * d⁻¹,by rw [h,map_mul,map_mul,map_inv,map_inv,ha]; group⟩
  have hm : mappingClassOf S.P S.M f ∈
      referenceOrderedTupleStabilizer S.M (fun i => (K.axis i).deck) := by
    apply (markingClassOf_mem_referenceOrderedTupleStabilizer _ _ _).mpr
    intro i
    obtain ⟨d,hd⟩ := hh i
    exact ⟨d,Or.inl hd⟩
  refine ⟨⟨⟨_,hm⟩,?_⟩,hf⟩
  apply funext
  intro i
  change mappingClassOf S.P S.M f • ConjClasses.mk (K.axis i).deck = _
  rw [markingClassOf_conjClass]
  obtain ⟨d,hd⟩ := hh i
  exact ConjClasses.mk_eq_mk_iff_isConj.mpr (isConj_iff.mpr ⟨d,hd.symm⟩).symm

def identify (C : RootChamber S w K.axis) : H ≃* T K.axis where
  toFun u := (K.oriented u).choose
  invFun k := ⟨k.val.val,C.fixes k⟩
  left_inv u := Subtype.ext (K.oriented u).choose_spec
  right_inv k := Subtype.ext (Subtype.ext (K.oriented ⟨_,C.fixes k⟩).choose_spec)
  map_mul' u v := by
    apply Subtype.ext
    apply Subtype.ext
    change (K.oriented (u * v)).choose.val.val =
      (K.oriented u).choose.val.val * (K.oriented v).choose.val.val
    rw [(K.oriented _).choose_spec,(K.oriented _).choose_spec,(K.oriented _).choose_spec]
    rfl

end NeckCut

end Fixed
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Leading
