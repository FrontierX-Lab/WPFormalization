import Papers.WP.Proof.Local.PositiveTupleSplit.Elementary

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
universe u v
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups Classical ENNReal
namespace WP.V5.Stage1.PositiveTupleSplit
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.BasedCarrier
open WP.V5.Local.TupleAnnular WP.V5.Local.CyclicSupport WP.V5.Local.FixedTuple
open WP.V5.Local.CarrierPartition WP.V5.Local.SupportConjugation
open WP.External.HyperbolicPacking WP.External.ShortSupportingPieceGeometry

variable (B : BorderedGeometry.{u,v}) (hc : B.surface.domain=univ) (h : DeckRegularity B.surface)

def parabolicTupleSubset (j : ℕ) : Set (PrimitiveDeckTuple (sourceGroup B.surface h) j) :=
  {a | ParabolicSupport B h (tupleGeneratedGroup (fun i => (a.val i : PSL2)))}

def simpleCyclicTupleSubset (j : ℕ) : Set (PrimitiveDeckTuple (sourceGroup B.surface h) j) :=
  {a | SimpleCyclicSupport B hc h (tupleGeneratedGroup (fun i => (a.val i : PSL2)))}

lemma tupleGeneratedGroup_conjugate {j : ℕ} (a : Fin j → PSL2) (g : PSL2) :
    (tupleGeneratedGroup a).map (MulAut.conj g).toMonoidHom=
      tupleGeneratedGroup (fun i => g*a i*g⁻¹) := by
  apply le_antisymm
  · rw [Subgroup.map_le_iff_le_comap]
    exact tupleGeneratedGroup_le a _ (fun i => tuple_atom_mem (fun i => g*a i*g⁻¹) i)
  · exact tupleGeneratedGroup_le _ _ (fun i => Subgroup.mem_map.mpr ⟨a i,tuple_atom_mem a i,rfl⟩)

lemma nonaxial_trace_two (p : PSL2) (hp : p ∈ (sourceGroup B.surface h).val.group)
    (hn : ¬IsAxial p) :
    ∃ A : SL(2,ℝ), (QuotientGroup.mk A : PSL2)=p ∧ |Matrix.trace A.val|=2 := by
  obtain ⟨A,hA⟩ := QuotientGroup.mk_surjective p
  let _ : DiscreteTopology (Deck (sourceGroup B.surface h)) := (sourceGroup B.surface h).property.1
  have hge := ParabolicCut.abs_trace_ge_two (sourceGroup B.surface h).val.group
    (sourceGroup B.surface h).property.2 A (hA.symm ▸ hp)
  refine ⟨A,hA,le_antisymm (le_of_not_gt ?_) hge⟩
  intro hh
  apply hn
  rw [←hA]
  exact (isAxial_mk_iff A).mpr hh

lemma parabolicSupport_map_conjugate (H : Subgroup PSL2) (g : Deck (sourceGroup B.surface h))
    (he : ParabolicSupport B h H) :
    ParabolicSupport B h (H.map (MulAut.conj (g : PSL2)).toMonoidHom) := by
  obtain ⟨p,hp,hH,A,hA,ht⟩ := he
  refine ⟨(g : PSL2)*p*(g : PSL2)⁻¹,primitive_conjugate _ g p hp,?_,?_⟩
  · rw [hH,MonoidHom.map_zpowers]
    rfl
  · apply nonaxial_trace_two B h _ (primitive_conjugate _ g p hp).1
    intro hh
    exact trace_two_not_axial A hA ht ((isAxial_conjugate_iff _ _).mp hh)

lemma simpleSupport_map_conjugate (H : Subgroup PSL2) (g : Deck (sourceGroup B.surface h))
    (he : SimpleCyclicSupport B hc h H) :
    SimpleCyclicSupport B hc h (H.map (MulAut.conj (g : PSL2)).toMonoidHom) := by
  obtain ⟨r,hH,hs⟩ := he
  refine ⟨conjugateAxis _ g r,?_,?_⟩
  · rw [hH,MonoidHom.map_zpowers]
    rfl
  · rw [source_class_conjugate_axis B.surface hc B.curves h g r]
    exact hs

lemma parabolicTupleSubset_forward (j : ℕ) (g : Deck (sourceGroup B.surface h))
    (a : PrimitiveDeckTuple (sourceGroup B.surface h) j) (ha : a ∈ parabolicTupleSubset B h j) :
    conjugateTuple (sourceGroup B.surface h) j g a ∈ parabolicTupleSubset B h j := by
  change ParabolicSupport B h (tupleGeneratedGroup (fun i => (g : PSL2)*(a.val i : PSL2)*(g : PSL2)⁻¹))
  rw [←tupleGeneratedGroup_conjugate]
  exact parabolicSupport_map_conjugate B h _ g ha

lemma simpleCyclicTupleSubset_forward (j : ℕ) (g : Deck (sourceGroup B.surface h))
    (a : PrimitiveDeckTuple (sourceGroup B.surface h) j) (ha : a ∈ simpleCyclicTupleSubset B hc h j) :
    conjugateTuple (sourceGroup B.surface h) j g a ∈ simpleCyclicTupleSubset B hc h j := by
  change SimpleCyclicSupport B hc h (tupleGeneratedGroup (fun i => (g : PSL2)*(a.val i : PSL2)*(g : PSL2)⁻¹))
  rw [←tupleGeneratedGroup_conjugate]
  exact simpleSupport_map_conjugate B hc h _ g ha

lemma parabolicTupleSubset_invariant (j : ℕ) :
    ConjugationInvariant (sourceGroup B.surface h) j (parabolicTupleSubset B h j) := by
  intro g a
  constructor
  · intro ha
    have hh := parabolicTupleSubset_forward B h j g⁻¹ (conjugateTuple _ j g a) ha
    have hi := (conjugateTupleEquiv (sourceGroup B.surface h) j g).left_inv a
    exact hi ▸ hh
  · exact parabolicTupleSubset_forward B h j g a

lemma simpleCyclicTupleSubset_invariant (j : ℕ) :
    ConjugationInvariant (sourceGroup B.surface h) j (simpleCyclicTupleSubset B hc h j) := by
  intro g a
  constructor
  · intro ha
    have hh := simpleCyclicTupleSubset_forward B hc h j g⁻¹ (conjugateTuple _ j g a) ha
    have hi := (conjugateTupleEquiv (sourceGroup B.surface h) j g).left_inv a
    exact hi ▸ hh
  · exact simpleCyclicTupleSubset_forward B hc h j g a

lemma support_subsets_disjoint (SP : SupportingPieceClassics B hc) (j : ℕ) :
    Disjoint (parabolicTupleSubset B h j) (simpleCyclicTupleSubset B hc h j) ∧
    Disjoint (parabolicTupleSubset B h j) (nonannularPrimitiveTupleSubset B hc h SP j) ∧
    Disjoint (simpleCyclicTupleSubset B hc h j) (nonannularPrimitiveTupleSubset B hc h SP j) := by
  refine ⟨Set.disjoint_left.mpr ?_,Set.disjoint_left.mpr ?_,Set.disjoint_left.mpr ?_⟩
  · intro a hp hs
    exact parabolic_simple_disjoint B hc h _ ⟨hp,hs⟩
  · rintro a hp ⟨Y,hY⟩
    exact parabolic_no_support B hc h (fun i => (a.val i : PSL2)) hp SP Y hY
  · rintro a hs ⟨Y,hY⟩
    exact simple_cyclic_no_support B hc h (fun i => (a.val i : PSL2)) hs SP Y hY

end WP.V5.Stage1.PositiveTupleSplit
