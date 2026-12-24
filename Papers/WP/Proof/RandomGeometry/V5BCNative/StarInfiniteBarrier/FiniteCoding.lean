import Papers.WP.Proof.RandomGeometry.V5BCNative.StarInfiniteBarrier.Dictionary
import Papers.WP.Proof.RandomGeometry.V5BCNative.FiniteForestCodingProposal.Target
import Papers.WP.Proof.RandomGeometry.V5BCNative.FiniteForestGeometry.Rotation

/-! OWN point augmentation and true finite-completion support. The only
pending classical parameter is the separately recorded deterministic BASE
coding target, never a probability, cactus, limit or point-matching field. -/
noncomputable section
namespace WP.V5.Brownian.BC.StarInfiniteBarrier
open Common VertexRoot FirstCut StarPrefixCarrier StarFiniteCompletion FiniteChainCompletion
open FiniteAnySidePriorProposal FiniteAnySideBaseProposal FiniteUniformRootMark
open FiniteForestCodingProposal AreaPointAugmentation FiniteForestGeometry
open WP.V5.Brownian.BC.Geometry CyclicReroot

/-- The actual target triangle point is obtained by the inverse of the
rotation forced by the TWO recorded corner ports. All other data stay literal. -/
theorem actual_full_representation_of_base (q : MarkedCode) (d : FiniteForestSeed)
    (hq : StrictAdmissible 0 (forgetMark q).1 (forgetMark q).2)
    (hb : FiniteMarkedForestBaseRepresents q d) :
    ∃ q' : MarkedCode, forgetMark q'=forgetMark q ∧
      StrictAdmissible 0 (forgetMark q').1 (forgetMark q').2 ∧
      FiniteMarkedForestRepresents q' d := by
  let e : Triangle ≃ Triangle := triangleCycle^(rootTurn q d).val
  let z : Triangle := e.symm d.2.1.2.2.2
  have he : triangleCycle^[(rootTurn q d).val] z=d.2.1.2.2.2 := by
    change (fun y => e y) z=_
    exact e.apply_symm_apply _
  have hd : replaceForestPoint d (triangleCycle^[(rootTurn q d).val] z)=d := by
    rw [he]
    obtain ⟨p,⟨⟨x,⟨i,⟨j,u⟩⟩⟩,ts⟩⟩ := d
    rfl
  have hf := actual_full_point_representation_of_base q d hb z
  rw [hd] at hf
  exact ⟨replaceMarkedPoint q z,rfl,hq,hf⟩

theorem actual_full_finite_coding (C : PriorFiniteForestBaseCodingTarget)
    (d : FiniteForestSeed) (hb : BlobPatchCell d.1 d.2.1.1)
    (hc : ∀ p : BlackPort d.1,StrictAdmissible (Real.pi/2) (d.2.2 p).1 (d.2.2 p).2) :
    ∃ q : MarkedCode,StrictAdmissible 0 (forgetMark q).1 (forgetMark q).2 ∧
      FiniteMarkedForestRepresents q d := by
  obtain ⟨q,hq,hbase⟩ := C d hb hc
  obtain ⟨q',_,hq',hfull⟩ := actual_full_representation_of_base q d hq hbase
  exact ⟨q',hq',hfull⟩

/-- True pi/2 admissibility of ALL finite-completion children, including
the active completion and every unchanged ordinary child. -/
theorem actual_all_completion_children_strict (d : InfiniteStarSeed)
    (ho : ∀ j : OtherPort d.1 d.2.2.1,
      StrictAdmissible (Real.pi/2) (d.2.2.2.1 j).1 (d.2.2.2.1 j).2) (h : ℕ) :
    ∀ p : BlackPort d.1,StrictAdmissible (Real.pi/2)
      ((finiteSeed d (completion (halfSpineGeometry d.2.2.2.2) h)).2.2 p).1
      ((finiteSeed d (completion (halfSpineGeometry d.2.2.2.2) h)).2.2 p).2 := by
  classical
  intro p
  by_cases hp : p=d.2.2.1
  · have he : (finiteSeed d (completion (halfSpineGeometry d.2.2.2.2) h)).2.2 p=
        completion (halfSpineGeometry d.2.2.2.2) h := by
      exact dite_eq_left hp
    rw [he]
    exact actual_half_completion_strict d.2.2.2.2 h
  · have he : (finiteSeed d (completion (halfSpineGeometry d.2.2.2.2) h)).2.2 p=
        d.2.2.2.1 ⟨p,hp⟩ := by
      exact dite_eq_right hp
    rw [he]
    exact ho ⟨p,hp⟩

end WP.V5.Brownian.BC.StarInfiniteBarrier
