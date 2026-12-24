import Papers.WP.Proof.Local.Joint.CanonicalDeck
import Papers.WP.Proof.Local.T0.PSLActionGeometry

/-! The fixed actual source deck subgroup is discrete from its already
registered proper-orbit and free-action properties. This is a proof, not an
additional DeckRegularity field. The effective PSL action is used throughout. -/
noncomputable section
universe u
open scoped UpperHalfPlane
namespace WP.V5.Stage1.CollarLifted
open WP.External.HyperbolicPacking WP.V5.Local.Joint Set Metric

/-- Discreteness is derived on the canonical effective PSL preimage of the
same original deck-isometry group. No SL inverse-image freeness is used. -/
theorem actual_sourceDeck_discrete (S : QuotientSurface.{u}) :
    DiscreteTopology (sourceDeck S) := by
  classical
  let f : sourceDeck S → ℝ := fun a =>
    if a=1 then 1 else dist UpperHalfPlane.I ((a : WP.V5.Local.PSL2) • UpperHalfPlane.I)
  have hf (a : sourceDeck S) : 0 < f a := by
    dsimp [f]
    split_ifs with ha
    · norm_num
    · apply dist_pos.mpr
      intro he
      exact ha (sourceDeck_free S a UpperHalfPlane.I he.symm)
  have hgap (s : Finset (sourceDeck S)) : ∃ ε : ℝ, 0 < ε ∧ ∀ a ∈ s, ε ≤ f a := by
    induction s using Finset.induction with
    | empty => exact ⟨1,by norm_num,by simp⟩
    | @insert a s ha ih =>
      obtain ⟨ε,hε,he⟩ := ih
      refine ⟨min ε (f a),lt_min hε (hf a),?_⟩
      intro b hb
      rcases Finset.mem_insert.mp hb with rfl | hb
      · exact min_le_right _ _
      · exact (min_le_left _ _).trans (he b hb)
  have hfinite := sourceDeck_proper S UpperHalfPlane.I 1
  let s := hfinite.toFinset
  obtain ⟨ε,hε,he⟩ := hgap s
  have hu : IsOpen {a : sourceDeck S |
      dist UpperHalfPlane.I ((a : WP.V5.Local.PSL2) • UpperHalfPlane.I) < min 1 ε} := by
    apply isOpen_lt _ continuous_const
    exact continuous_const.dist (continuous_subtype_val.smul continuous_const)
  have hset : {a : sourceDeck S |
      dist UpperHalfPlane.I ((a : WP.V5.Local.PSL2) • UpperHalfPlane.I) < min 1 ε} = {1} := by
    ext a
    constructor
    · intro ha
      change dist UpperHalfPlane.I ((a : WP.V5.Local.PSL2) • UpperHalfPlane.I) < min 1 ε at ha
      apply Set.mem_singleton_iff.mpr
      by_contra hne
      have has : a ∈ s := by
        apply hfinite.mem_toFinset.mpr
        change dist UpperHalfPlane.I ((a : WP.V5.Local.PSL2) • UpperHalfPlane.I) ≤ 1
        exact ha.le.trans (min_le_left _ _)
      have hg := he a has
      have hfa : f a = dist UpperHalfPlane.I ((a : WP.V5.Local.PSL2) • UpperHalfPlane.I) := by
        dsimp [f]
        rw [ite_eq_right hne]
      rw [hfa] at hg
      exact (not_lt_of_ge hg) (ha.trans_le (min_le_right _ _))
    · intro ha
      rw [Set.mem_singleton_iff.mp ha]
      change dist UpperHalfPlane.I (((1 : sourceDeck S) : WP.V5.Local.PSL2) • UpperHalfPlane.I) < min 1 ε
      simpa only [Subgroup.coe_one,one_smul,dist_self] using lt_min (by norm_num : (0 : ℝ) < 1) hε
  rw [hset] at hu
  exact discreteTopology_of_isOpen_singleton_one hu

end WP.V5.Stage1.CollarLifted
