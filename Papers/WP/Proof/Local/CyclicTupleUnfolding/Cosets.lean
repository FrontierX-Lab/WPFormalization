import Papers.WP.Proof.Local.CyclicTupleUnfolding.TupleGroup
import Papers.WP.Proof.Local.PhysicalReindex.Coset

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set
open scoped UpperHalfPlane Classical
namespace WP.V5.Stage1.CyclicUnfold
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.RootClosed WP.V5.Local.TupleAnnular
open WP.V5.Local.CosetUnfolding WP.V5.Local.FixedTuple WP.V5.Local.PhysicalReindex

/-- Equal actual cyclic subgroup conjugates determine the SAME left coset,
because the actual primitive cyclic normalizer has already been proved. -/
theorem primitive_cyclic_coset_eq (Gamma : SurfaceGroup) (c : Deck Gamma)
    (hc : NativePrimitive Gamma c) (g k : Deck Gamma)
    (he : subgroupPSL Gamma ((Subgroup.zpowers c).map (MulAut.conj g).toMonoidHom)=
      subgroupPSL Gamma ((Subgroup.zpowers c).map (MulAut.conj k).toMonoidHom)) :
    (QuotientGroup.mk g : Deck Gamma ⧸ Subgroup.zpowers c)=QuotientGroup.mk k := by
  have hn : (Subgroup.zpowers c).map (MulAut.conj g).toMonoidHom=
      (Subgroup.zpowers c).map (MulAut.conj k).toMonoidHom :=
    Subgroup.map_injective (f:=Gamma.val.group.subtype) Subtype.val_injective he
  rw [MonoidHom.map_zpowers,MonoidHom.map_zpowers] at hn
  have hh := congrArg (fun K : Subgroup (Deck Gamma) => K.map (MulAut.conj g⁻¹).toMonoidHom) hn
  rw [MonoidHom.map_zpowers,MonoidHom.map_zpowers] at hh
  change Subgroup.zpowers (g⁻¹*(g*c*g⁻¹)*(g⁻¹)⁻¹)=
    Subgroup.zpowers (g⁻¹*(k*c*k⁻¹)*(g⁻¹)⁻¹) at hh
  have hg : g⁻¹*(g*c*g⁻¹)*(g⁻¹)⁻¹=c := by group
  have hk : g⁻¹*(k*c*k⁻¹)*(g⁻¹)⁻¹=(g⁻¹*k)*c*(g⁻¹*k)⁻¹ := by group
  rw [hg,hk] at hh
  apply QuotientGroup.eq.mpr
  rw [←primitive_zpowers_normalizer Gamma c hc]
  apply Subgroup.mem_normalizer_iff_map_conj_eq.mpr
  rw [MonoidHom.map_zpowers]
  exact hh.symm

/-- ONE common cyclic coset for a positive actual primitive tuple is unique.
No per-entry conjugators or supplied uniqueness certificate are inputs. -/
theorem cyclic_tuple_coset_unique (Gamma : SurfaceGroup) (c : Deck Gamma)
    (hc : NativePrimitive Gamma c) {j : ℕ} (hj : 0<j)
    (a : PrimitiveDeckTuple Gamma j) (g k : Deck Gamma)
    (hg : ∀ i, (g : PSL2)⁻¹*(a.val i : PSL2)*(g : PSL2)∈subgroupPSL Gamma (Subgroup.zpowers c))
    (hk : ∀ i, (k : PSL2)⁻¹*(a.val i : PSL2)*(k : PSL2)∈subgroupPSL Gamma (Subgroup.zpowers c)) :
    (QuotientGroup.mk g : Deck Gamma ⧸ Subgroup.zpowers c)=QuotientGroup.mk k := by
  apply primitive_cyclic_coset_eq Gamma c hc g k
  exact ((positive_tuple_containment_iff_group_eq Gamma c hj a g).mp hg).symm.trans
    ((positive_tuple_containment_iff_group_eq Gamma c hj a k).mp hk)

/-- Existence and uniqueness for the library's FIXED q.out representative.
No equivariance or measurable choice of coset representatives is assumed. -/
theorem cyclic_tuple_coset_exists_unique (Gamma : SurfaceGroup) (c : Deck Gamma)
    (hc : NativePrimitive Gamma c) {j : ℕ} (hj : 0<j) (a : PrimitiveDeckTuple Gamma j)
    (ha : a∈cyclicOrbitTupleSubset Gamma c j) :
    ∃! q : Deck Gamma ⧸ Subgroup.zpowers c, ∀ i,
      (q.out : PSL2)⁻¹*(a.val i : PSL2)*(q.out : PSL2)∈subgroupPSL Gamma (Subgroup.zpowers c) := by
  obtain ⟨g,hg⟩ := (cyclicOrbitTupleSubset_mem_iff Gamma c hj a).mp ha
  refine ⟨QuotientGroup.mk g,tuple_membership_coset_out Gamma (Subgroup.zpowers c) _ g hg,?_⟩
  intro q hq
  have he := cyclic_tuple_coset_unique Gamma c hc hj a q.out g hq hg
  simpa only [QuotientGroup.out_eq'] using he

end WP.V5.Stage1.CyclicUnfold
