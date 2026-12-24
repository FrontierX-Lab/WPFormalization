import Papers.WP.Proof.Local.PositiveGenusFramePair.Screen
import Papers.WP.Proof.Local.CutPairInterior.Trace
import Papers.WP.Proof.Local.CyclicSupport.Algebra
import Papers.WP.Proof.Local.FixedTuple.Definitions
import Papers.WP.Proof.Local.FunnelConfinement.Frame

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set
open scoped UpperHalfPlane MatrixGroups Classical
namespace WP.V5.Local.FramePair
open WP.V5.Stage1 WP.V5.Local WP.V5.Local.Representation WP.V5.Local.TupleIntegral
open WP.V5.Local.TupleAnnular WP.V5.Local.CyclicSupport WP.V5.Local.BasedCarrier WP.V5.Local.FixedTuple WP.V5.Local.FunnelConfinement
open WP.V5.Local.ConformalWitness.IntersectionCandidate WP.V5.Local.ConformalWitness.BasedLoops
open WP.V5.Local.CutPairInterior
open WP.External.HyperbolicPacking WP.External.ShortLoopStraighteningGeometry
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.PrimitiveAxisBridge
variable (Gamma : SurfaceGroup) (l : SL2Lift (Deck Gamma))
  [IsCancelSMul l.group ℍ]

/-- Same original effective generator of the given actual primitive axis. -/
def axisEndpoint (u : PrimitiveAxis (DeckGroup l.group) univ) : Deck Gamma:=
  l.equivalence ((deckEquiv l.group).symm u.deck)

theorem axisEndpoint_primitive (u : PrimitiveAxis (DeckGroup l.group) univ) :
    IsPrimitiveIn Gamma.val.group (axisEndpoint Gamma l u:PSL2) := by
  let e : DeckGroup l.group≃*Deck Gamma:=(deckEquiv l.group).symm.trans l.equivalence
  have hp (b : Deck Gamma) (m : ℕ) (hm : 2 ≤ m) : b^m≠e u.deck:=by
    intro he
    apply u.primitive (e.symm b) m hm
    apply e.injective
    rw [map_pow,MulEquiv.apply_symm_apply]
    exact he
  refine ⟨(axisEndpoint Gamma l u).property,?_,?_⟩
  · intro he
    exact hp 1 2 (by norm_num) (by simpa only [one_pow] using (Subtype.ext he).symm)
  · intro b hb m hm he
    exact hp ⟨b,hb⟩ m hm (Subtype.ext he)

/-- Genuine once crossing distinguishes the actual original deck entries,
so the same source tuple is ordered and injective. -/
theorem once_pair_endpoints_injective
    (u : Fin 2→PrimitiveAxis (DeckGroup l.group) univ)
    (hs : (FreeLoops.primitiveLoop l.group (u 0)).Simple)
    (hc : SingleCrossing (FreeLoops.primitiveLoop l.group (u 0)) (FreeLoops.primitiveLoop l.group (u 1))) :
    Function.Injective (fun i=>axisEndpoint Gamma l (u i)) := by
  have hclass:=original_singleCrossing_classes_distinct l.group (u 0) (u 1) hs hc
  have hne : axisEndpoint Gamma l (u 0)≠axisEndpoint Gamma l (u 1):=by
    intro he
    have hd : (u 0).deck=(u 1).deck:=
      (deckEquiv l.group).symm.injective (l.equivalence.injective he)
    apply hclass
    apply (Classes.class_eq_iff l.group _ _).mpr
    exact ⟨1,Or.inl (by simpa only [one_mul,mul_one,inv_one] using hd.symm)⟩
  intro i j he
  fin_cases i <;> fin_cases j
  · rfl
  · exact (hne he).elim
  · exact (hne he.symm).elim
  · rfl

/-- Actual once-crossing primitive generators cannot generate a cyclic
subgroup. This is an algebraic consequence of the original primitive signs
and true class distinction, not a topological carrier assumption. -/
theorem once_pair_generated_not_isCyclic
    (u : Fin 2→PrimitiveAxis (DeckGroup l.group) univ)
    (hs : (FreeLoops.primitiveLoop l.group (u 0)).Simple)
    (hc : SingleCrossing (FreeLoops.primitiveLoop l.group (u 0)) (FreeLoops.primitiveLoop l.group (u 1))) :
    ¬IsCyclic (tupleGeneratedGroup (fun i=>(axisEndpoint Gamma l (u i):PSL2))) := by
  intro hcyc
  obtain ⟨i,_hi,hpair⟩:=cyclic_tuple_generated_by_entry Gamma.val.group
    (fun i=>(axisEndpoint Gamma l (u i):PSL2)) (by norm_num)
    (fun i=>axisEndpoint_primitive Gamma l (u i)) hcyc
  have hrel : (axisEndpoint Gamma l (u 1):PSL2)=(axisEndpoint Gamma l (u 0):PSL2) ∨
      (axisEndpoint Gamma l (u 1):PSL2)=(axisEndpoint Gamma l (u 0):PSL2)⁻¹ := by
    fin_cases i
    · simpa using hpair 1
    · have ht : (axisEndpoint Gamma l (u 0):PSL2)=(axisEndpoint Gamma l (u 1):PSL2) ∨
          (axisEndpoint Gamma l (u 0):PSL2)=(axisEndpoint Gamma l (u 1):PSL2)⁻¹:=by simpa using hpair 0
      rcases ht with he|he
      · exact Or.inl he.symm
      · exact Or.inr (by simpa only [inv_inv] using (congrArg Inv.inv he).symm)
  have hclass:=original_singleCrossing_classes_distinct l.group (u 0) (u 1) hs hc
  let e : DeckGroup l.group≃*Deck Gamma:=(deckEquiv l.group).symm.trans l.equivalence
  apply hclass
  apply (Classes.class_eq_iff l.group _ _).mpr
  refine ⟨1,?_⟩
  rcases hrel with he|he
  · left
    simpa only [one_mul,mul_one,inv_one] using e.injective (Subtype.ext he)
  · right
    have he' : e (u 1).deck=e ((u 0).deck⁻¹):=by
      rw [map_inv]
      exact Subtype.ext he
    simpa only [one_mul,mul_one,inv_one] using e.injective he'

/-- The original screen at x now supplies an actual source PrimitiveDeckTuple
in the ORIGINAL frame window and its SAME original simple once-crossing axes.
The noncyclic subgroup conclusion is proved, not a source field. -/
theorem actual_screen_has_noncyclic_primitive_window_tuple (x : PSL2) (n : ℕ)
    (hScreen : alternatingPair (reframedSurface Gamma x) n) :
    ∃a : PrimitiveDeckTuple Gamma 2,x∈windowFrames Gamma (n:ℝ) 2 a ∧
      ¬IsCyclic (tupleGeneratedGroup (fun i=>(a.val i:PSL2))) ∧
      ∃u : Fin 2→PrimitiveAxis (DeckGroup l.group) univ,
        SingleCrossing (FreeLoops.primitiveLoop l.group (u 0)) (FreeLoops.primitiveLoop l.group (u 1)) ∧
        ∀i,axisEndpoint Gamma l (u i)=a.val i ∧
          (FreeLoops.primitiveLoop l.group (u i)).Simple ∧ (u i).period≤(n:ℝ) := by
  obtain ⟨u,hCross,hu⟩:=actual_reframed_screen_short_once_pair Gamma l x n hScreen
  let a : PrimitiveDeckTuple Gamma 2:=⟨fun i=>axisEndpoint Gamma l (u i),
    once_pair_endpoints_injective Gamma l u (hu 0).1 hCross,fun i=>axisEndpoint_primitive Gamma l (u i)⟩
  refine ⟨a,?_,once_pair_generated_not_isCyclic Gamma l u (hu 0).1 hCross,u,hCross,?_⟩
  · intro i
    change displacement (x⁻¹*(axisEndpoint Gamma l (u i):PSL2)*x)≤(n:ℝ)
    rw [←displacement_frame_basepoint]
    exact (hu i).2.2
  · intro i
    exact ⟨rfl,(hu i).1,(hu i).2.1⟩

end WP.V5.Local.FramePair
