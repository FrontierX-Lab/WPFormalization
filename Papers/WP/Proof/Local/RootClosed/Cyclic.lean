import Papers.WP.Proof.Local.FilledComponent.BasedCarrier

/-! Root closure of actual primitive cyclic subgroups follows algebraically
from the existing actual Fuchsian cyclic-centralizer theorem. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
open Set
open scoped UpperHalfPlane Classical
namespace WP.V5.Local.RootClosed
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.BasedCarrier

universe u
def Primitive {G : Type u} [Group G] (a : G) : Prop :=
  a ≠ 1 ∧ ∀ b : G, ∀ m : ℕ, 2 ≤ m → b^m ≠ a

abbrev NativePrimitive (Gamma : SurfaceGroup) (a : Deck Gamma) := Primitive a

theorem native_centralizer (Gamma : SurfaceGroup) (a : Deck Gamma) (ha : a ≠ 1) :
    ∃ c : Deck Gamma, ∀ b : Deck Gamma, Commute a b ↔ b ∈ Subgroup.zpowers c := by
  let _ : DiscreteTopology (Deck Gamma) := Gamma.property.1
  let _ : IsCancelSMul (Deck Gamma) ℍ :=
    UniformPrimitiveProof.free_psl_of_discrete_torsionFree Gamma.val.group Gamma.property.2
  have ha' : (a : PSL2) ≠ 1 := fun he => ha (Subtype.ext he)
  obtain ⟨c,hc,hInf,hCent⟩ := WP.V5.ClassicalFuchsian.exists_cyclic_centralizer Gamma.val.group a a.property ha'
  refine ⟨⟨c,hc⟩,?_⟩
  intro b
  constructor
  · intro hb
    have hb' : Commute (a : PSL2) (b : PSL2) := congrArg (fun d : Deck Gamma => (d : PSL2)) hb.eq
    obtain ⟨n,hn⟩ := Subgroup.mem_zpowers_iff.mp ((hCent b b.property).mp hb')
    exact Subgroup.mem_zpowers_iff.mpr ⟨n,Subtype.ext hn⟩
  · intro hb
    obtain ⟨n,hn⟩ := Subgroup.mem_zpowers_iff.mp hb
    have hb' : (b : PSL2) ∈ Subgroup.zpowers c :=
      Subgroup.mem_zpowers_iff.mpr ⟨n,congrArg (fun d : Deck Gamma => (d : PSL2)) hn⟩
    exact Subtype.ext ((hCent b b.property).mpr hb').eq

theorem primitive_cyclic_root_closed (Gamma : SurfaceGroup) (c b : Deck Gamma)
    (hc : NativePrimitive Gamma c) (m : ℕ) (hm : 0 < m) (hb : b^m ∈ Subgroup.zpowers c) :
    b ∈ Subgroup.zpowers c := by
  by_cases hbe : b = 1
  · rw [hbe]; exact (Subgroup.zpowers c).one_mem
  have hbm : b^m ≠ 1 := fun he => hbe (Gamma.property.2 b m hm he)
  obtain ⟨d,hCent⟩ := native_centralizer Gamma (b^m) hbm
  have hbD : b ∈ Subgroup.zpowers d := (hCent b).mp ((Commute.refl b).pow_left m)
  have hcD : c ∈ Subgroup.zpowers d := by
    apply (hCent c).mp
    obtain ⟨n,hn⟩ := Subgroup.mem_zpowers_iff.mp hb
    rw [← hn]
    exact (Commute.refl c).zpow_left n
  have hcP : WP.V5.RootedHolonomy.PrimitiveIn Gamma.val.group (c : PSL2) := by
    refine ⟨c.property,fun he => hc.1 (Subtype.ext he),?_⟩
    intro b hb m hm he
    exact hc.2 ⟨b,hb⟩ m hm (Subtype.ext he)
  have hcZD : (c : PSL2) ∈ Subgroup.zpowers (d : PSL2) := by
    obtain ⟨n,hn⟩ := Subgroup.mem_zpowers_iff.mp hcD
    exact Subgroup.mem_zpowers_iff.mpr ⟨n,congrArg (fun x : Deck Gamma => (x : PSL2)) hn⟩
  rcases WP.V5.RootedHolonomy.primitive_eq_generator_or_inverse Gamma.val.group d.property hcP hcZD with he | he
  · have he' : c = d := Subtype.ext he
    rwa [he']
  · have he' : c = d⁻¹ := Subtype.ext he
    rwa [he',Subgroup.zpowers_inv]

variable {G : Type u} [Group G]

theorem primitive_map (e : G ≃* G) (a : G)
    (ha : Primitive a) : Primitive (e a) := by
  refine ⟨?_,?_⟩
  · intro he
    apply ha.1
    exact e.injective (he.trans e.map_one.symm)
  · intro b m hm he
    apply ha.2 (e.symm b) m hm
    calc
      (e.symm b)^m = e.symm (b^m) := (map_pow e.symm b m).symm
      _ = e.symm (e a) := congrArg e.symm he
      _ = a := e.symm_apply_apply a

theorem axis_native_primitive (Gamma : SurfaceGroup) (a : PSLAxis Gamma) : NativePrimitive Gamma a.deck := by
  refine ⟨?_,fun b m hm => a.primitive b m hm⟩
  intro he
  exact axial_ne_one (show IsAxial (a.deck : PSL2) from
    ⟨a.axis,a.isometry,a.period,a.period_pos,a.translates⟩) (congrArg (fun b : Deck Gamma => (b : PSL2)) he)

end WP.V5.Local.RootClosed
