import Papers.WP.Proof.Local.RootClosed.Primitive

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
open Set
open scoped UpperHalfPlane Classical
namespace WP.V5.Stage1.CyclicUnfold
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.RootClosed

/-- The centralizer of an actual primitive deck element is its OWN cyclic
subgroup. Generator equality follows from ambient primitivity, not a supplied
normalizer or desired orbital identity. -/
theorem primitive_centralizer_mem (Gamma : SurfaceGroup) (c : Deck Gamma)
    (hc : NativePrimitive Gamma c) (b : Deck Gamma) (hb : Commute c b) :
    b ∈ Subgroup.zpowers c := by
  obtain ⟨d,hCent⟩ := native_centralizer Gamma c hc.1
  have hcD := (hCent c).mp (Commute.refl c)
  have hbD := (hCent b).mp hb
  have hcPSL := (native_primitive_iff_psl Gamma c).mp hc
  have hcDZ : (c : PSL2)∈Subgroup.zpowers (d : PSL2) := by
    obtain ⟨n,hn⟩ := Subgroup.mem_zpowers_iff.mp hcD
    exact Subgroup.mem_zpowers_iff.mpr ⟨n,congrArg (fun x : Deck Gamma => (x : PSL2)) hn⟩
  rcases WP.V5.RootedHolonomy.primitive_eq_generator_or_inverse Gamma.val.group d.property hcPSL hcDZ with he | he
  · have he' : c=d := Subtype.ext he
    rwa [he']
  · have he' : c=d⁻¹ := Subtype.ext he
    rwa [he',Subgroup.zpowers_inv]

/-- Actual maximal primitive cyclic subgroups have no additional deck
normalizer. Applies to BOTH parabolic and hyperbolic primitives. -/
theorem primitive_zpowers_normalizer (Gamma : SurfaceGroup) (c : Deck Gamma)
    (hc : NativePrimitive Gamma c) :
    Subgroup.normalizer (Subgroup.zpowers c)=Subgroup.zpowers c := by
  let _ : DiscreteTopology (Deck Gamma) := Gamma.property.1
  let _ : IsCancelSMul (Deck Gamma) UpperHalfPlane :=
    UniformPrimitiveProof.free_psl_of_discrete_torsionFree Gamma.val.group Gamma.property.2
  apply le_antisymm ?_ Subgroup.le_normalizer
  intro g hg
  have hConj : g⁻¹*c*g∈Subgroup.zpowers c :=
    (Subgroup.mem_normalizer_iff''.mp hg c).mp (Subgroup.mem_zpowers c)
  have hcc : Commute c (g⁻¹*c*g) := by
    obtain ⟨n,hn⟩ := Subgroup.mem_zpowers_iff.mp hConj
    rw [←hn]
    exact (Commute.refl c).zpow_right n
  have hccPSL : Commute (c : PSL2) ((g : PSL2)⁻¹*(c : PSL2)*(g : PSL2)) :=
    congrArg (fun x : Deck Gamma => (x : PSL2)) hcc.eq
  have hcgInv := WP.V5.ClassicalFuchsian.commute_of_commute_conjugate Gamma.val.group
    (c : PSL2) ((g : PSL2)⁻¹) c.property
    (fun he => hc.1 (Subtype.ext he)) (Gamma.val.group.inv_mem g.property) (by simpa only [inv_inv] using hccPSL)
  have hcgPSL : Commute (c : PSL2) (g : PSL2) := by simpa only [inv_inv] using hcgInv.inv_right
  exact primitive_centralizer_mem Gamma c hc g (Subtype.ext hcgPSL.eq)

/-- Root closure is a proved input for the actual primitive-subgroup tuple
transport, uniformly in parabolic/hyperbolic type and every positive power. -/
theorem primitive_zpowers_root_closed (Gamma : SurfaceGroup) (c : Deck Gamma)
    (hc : NativePrimitive Gamma c) :
    ∀ b : Deck Gamma, ∀ m : ℕ, 0 < m → b ^ m ∈ Subgroup.zpowers c → b ∈ Subgroup.zpowers c :=
  fun b m hm hb => primitive_cyclic_root_closed Gamma c b hc m hm hb

end WP.V5.Stage1.CyclicUnfold
