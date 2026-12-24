import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointFaceTransition

/-! A single finite set of deck markings controls all members of the opening. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Set Filter MeasureTheory Function
open scoped ENNReal Topology UpperHalfPlane MatrixGroups

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical.Face

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.V5.Local.BorderedSource WP.V5.Local.Joint WP.V5.Local.Statements
open WP.V5.GenuineChildCut WP.V5.BoundaryRelabelProposal WP.V5.Stage1.CoherentLift
open Leading


namespace Opening

variable {S : Fixed} (T : Opening S)

local notation "Z" => PositiveFNDomain S.g S.n
local notation "m" => positiveCoordinateMeasure S.g S.n

variable {J : Type} (D : J → S.Decomposition)

theorem finite_transition (j k : J) (z : Z) {K : Set Z} (hK : IsCompact K) :
    {a : S.G | ∃ x, T.transition D j k z a x ∈ K}.Finite := by
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp hK
  obtain ⟨ρ,hr,hu⟩ := T.represent D j id continuous_id (fun _ => z) continuous_const
  obtain ⟨τ,ht,hv⟩ := T.represent D k (fun y : T.Param × K => y.1) continuous_fst
    (fun y => y.2.val) (continuous_subtype_val.comp continuous_snd)
  let S₀ : Fixed := ⟨S.g,S.n,S.hs,0,fun _ => le_rfl⟩
  let F₀ := BorderedWP.cofiniteCoordinatesOfActualZeroSlice S₀.F
  have hf := finite_moves S.M ρ τ F₀ T.label (actualWPPeripheral_positive S.g S.n S.hs T.label)
    hr ht continuous_subtype_val (continuous_subtype_val.comp continuous_fst)
    T.good (fun y => T.good y.1)
  refine ((finite_hits S D k ((read S D j).symm z) hK).union hf).subset ?_
  rintro a ⟨x,hx⟩
  by_cases hp : 0 < x.val T.label
  · let y : T.Param × K := (x,⟨T.transition D j k z a x,hx⟩)
    refine Or.inr ⟨x,y,hp,rfl,meeting_of_move S.M (ρ x) (τ y) a ?_⟩
    rw [hu,hv]
    exact ((read (T.surface x) D k).symm_apply_apply _).symm
  rcases x with ⟨x,hx'⟩
  rcases hx' with rfl|⟨l,rfl⟩
  · exact Or.inl hx
  exact (hp (T.positive l T.label)).elim

variable [Fintype J]

theorem continuous_count (j : J) (z : Z) (t : Trim S.g S.n) :
    Continuous (fun x => count (T.surface x) D t.w ((read (T.surface x) D j).symm z)) := by
  change Continuous (fun x => ∑ k, ∑' a : S.G, t.w (T.transition D j k z a x))
  refine continuous_finsetSum _ fun k _ => ?_
  let s := T.finite_transition D j k z t.compact
  apply (continuous_finsetSum s.toFinset
    (fun a _ => t.continuous.comp (T.continuous_transition D j k z a))).congr
  intro x
  symm
  refine tsum_eq_sum (s := s.toFinset) (fun a ha => ?_)
  by_contra h
  exact ha (s.mem_toFinset.mpr ⟨x,t.inside h⟩)

end Opening


end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical.Face
