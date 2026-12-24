import Papers.WP.Proof.Local.CyclicTupleUnfolding.PrimitiveGroup
import Papers.WP.Proof.Local.PhysicalReindex.Group

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
open Set
open scoped UpperHalfPlane Classical
namespace WP.V5.Stage1.CyclicUnfold
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.TupleAnnular WP.V5.Local.FixedTuple
open WP.V5.Local.CosetUnfolding WP.V5.Local.PhysicalReindex

/-- A positive tuple of AMBIENT primitive elements contained in an actual
cyclic deck group generates that WHOLE cyclic group. -/
theorem positive_tuple_generates_zpowers (Gamma : SurfaceGroup) (c : Deck Gamma)
    {j : ℕ} (hj : 0<j) (a : PrimitiveDeckTuple Gamma j)
    (hle : tupleGeneratedGroup (fun i => (a.val i : PSL2))≤Subgroup.zpowers (c : PSL2)) :
    tupleGeneratedGroup (fun i => (a.val i : PSL2))=Subgroup.zpowers (c : PSL2) := by
  apply le_antisymm hle
  apply Subgroup.zpowers_le.mpr
  let i : Fin j := ⟨0,hj⟩
  have hm := hle (tuple_atom_mem (fun k => (a.val k : PSL2)) i)
  rcases WP.V5.RootedHolonomy.primitive_eq_generator_or_inverse Gamma.val.group c.property
    (a.property.2 i) hm with he | he
  · rw [←he]
    exact tuple_atom_mem (fun k => (a.val k : PSL2)) i
  · have hc : (c : PSL2)=(a.val i : PSL2)⁻¹ := by rw [he,inv_inv]
    rw [hc]
    exact (tupleGeneratedGroup (fun k => (a.val k : PSL2))).inv_mem (tuple_atom_mem _ i)

lemma cyclic_conjugate_group (Gamma : SurfaceGroup) (c g : Deck Gamma) :
    subgroupPSL Gamma ((Subgroup.zpowers c).map (MulAut.conj g).toMonoidHom)=
      Subgroup.zpowers ((g*c*g⁻¹ : Deck Gamma) : PSL2) := by
  rw [subgroupPSL,MonoidHom.map_zpowers,MonoidHom.map_zpowers]
  rfl

/-- Exact generated-group interpretation of one common cyclic coset.
No per-entry independent free conjugator is substituted. -/
theorem positive_tuple_containment_iff_group_eq (Gamma : SurfaceGroup) (c : Deck Gamma)
    {j : ℕ} (hj : 0<j) (a : PrimitiveDeckTuple Gamma j) (g : Deck Gamma) :
    (∀ i, (g : PSL2)⁻¹*(a.val i : PSL2)*(g : PSL2)∈subgroupPSL Gamma (Subgroup.zpowers c)) ↔
    tupleGeneratedGroup (fun i => (a.val i : PSL2))=
      subgroupPSL Gamma ((Subgroup.zpowers c).map (MulAut.conj g).toMonoidHom) := by
  constructor
  · intro ha
    have hle := (tuple_membership_iff_generated_conjugate Gamma (Subgroup.zpowers c)
      (fun i => (a.val i : PSL2)) g).mp ha
    change tupleGeneratedGroup (fun i => (a.val i : PSL2))≤
      subgroupPSL Gamma ((Subgroup.zpowers c).map (MulAut.conj g).toMonoidHom) at hle
    rw [cyclic_conjugate_group] at hle ⊢
    exact positive_tuple_generates_zpowers Gamma (g*c*g⁻¹) hj a hle
  · intro he
    exact (tuple_membership_iff_generated_conjugate Gamma (Subgroup.zpowers c)
      (fun i => (a.val i : PSL2)) g).mpr he.le

/-- The ACTUAL conjugacy class of the whole generated cyclic group. In
particular the empty tuple is NOT labelled as generating a nontrivial c. -/
def cyclicOrbitTupleSubset (Gamma : SurfaceGroup) (c : Deck Gamma) (j : ℕ) :
    Set (PrimitiveDeckTuple Gamma j) :=
  {a | ∃ g : Deck Gamma, tupleGeneratedGroup (fun i => (a.val i : PSL2))=
    subgroupPSL Gamma ((Subgroup.zpowers c).map (MulAut.conj g).toMonoidHom)}

theorem cyclicOrbitTupleSubset_mem_iff (Gamma : SurfaceGroup) (c : Deck Gamma)
    {j : ℕ} (hj : 0<j) (a : PrimitiveDeckTuple Gamma j) :
    a∈cyclicOrbitTupleSubset Gamma c j ↔ ∃ g : Deck Gamma,
      ∀ i, (g : PSL2)⁻¹*(a.val i : PSL2)*(g : PSL2)∈subgroupPSL Gamma (Subgroup.zpowers c) := by
  apply exists_congr
  intro g
  exact (positive_tuple_containment_iff_group_eq Gamma c hj a g).symm

lemma cyclicOrbitTupleSubset_forward (Gamma : SurfaceGroup) (c : Deck Gamma)
    {j : ℕ} (hj : 0<j) (k : Deck Gamma) (a : PrimitiveDeckTuple Gamma j)
    (ha : a∈cyclicOrbitTupleSubset Gamma c j) :
    conjugateTuple Gamma j k a∈cyclicOrbitTupleSubset Gamma c j := by
  obtain ⟨g,hg⟩ := (cyclicOrbitTupleSubset_mem_iff Gamma c hj a).mp ha
  apply (cyclicOrbitTupleSubset_mem_iff Gamma c hj _).mpr
  refine ⟨k*g,?_⟩
  intro i
  have he : (((k*g : Deck Gamma) : PSL2)⁻¹)*
      ((conjugateTuple Gamma j k a).val i : PSL2)*((k*g : Deck Gamma) : PSL2)=
      (g : PSL2)⁻¹*(a.val i : PSL2)*(g : PSL2) := by
    change ((k : PSL2)*(g : PSL2))⁻¹*((k : PSL2)*(a.val i : PSL2)*(k : PSL2)⁻¹)*
      ((k : PSL2)*(g : PSL2))=_
    group
  rw [he]
  exact hg i

lemma cyclicOrbitTupleSubset_invariant (Gamma : SurfaceGroup) (c : Deck Gamma)
    (j : ℕ) (hj : 0<j) : ConjugationInvariant Gamma j (cyclicOrbitTupleSubset Gamma c j) := by
  intro g a
  constructor
  · intro ha
    have hh := cyclicOrbitTupleSubset_forward Gamma c hj g⁻¹ (conjugateTuple Gamma j g a) ha
    have hi := (conjugateTupleEquiv Gamma j g).left_inv a
    exact hi ▸ hh
  · exact cyclicOrbitTupleSubset_forward Gamma c hj g a

end WP.V5.Stage1.CyclicUnfold
