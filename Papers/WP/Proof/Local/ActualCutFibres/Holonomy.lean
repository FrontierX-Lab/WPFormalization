import Papers.WP.Proof.Local.BorderedSource.NativeFamily

/-! Actual positive-boundary holonomy, not an arbitrary native gauge family.
These algebraic facts provide the well-definedness step of a genuine quotient
observable. Borel descent is a SEPARATE goal, never inferred from Quot.lift. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
open Set MeasureTheory
namespace WP.V5.ActualCutFibres
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.FN
open WP.V5.Local.BorderedWP
variable {R : CofiniteSurfaceGroup} {n : ℕ} (P : PeripheralSystem R.val n) (L : Fin n → ℝ)

/-- The ACTUAL image group of the literal holonomy, with the core-interior
witness already supplied by ordinary mixed-admissibility. -/
def representedCoreGroup (rho : BorderedWP.MarkedRepresentation P L) :
    {Gamma : SurfaceGroup // (interior (CoreCover.coreDomain Gamma.val.group)).Nonempty} :=
  ⟨BorderedWP.markedImage rho,rho.property.core_interior_nonempty⟩

/-- Pure actual holonomy range calculation, with the reference automorphism
surjective. It does not need a chosen quotient representative or a decoder. -/
theorem range_conjugacy_of_precomposition (rho sigma : FN.Representation R)
    (a : MulAut (Deck R.val)) (c : PSL2)
    (hc : ∀ b, sigma.hom b=c⁻¹*rho.hom (a b)*c) :
    rho.hom.range.map (MulAut.conj c⁻¹).toMonoidHom = sigma.hom.range := by
  ext y
  constructor
  · rintro ⟨x,⟨b,rfl⟩,he⟩
    refine ⟨a.symm b,?_⟩
    rw [hc]
    simpa using he
  · rintro ⟨b,rfl⟩
    refine ⟨rho.hom (a b),⟨a b,rfl⟩,?_⟩
    simpa using (hc b).symm

/-- Precomposition by the actual reference marking automorphism changes no
image subgroup. The only change of gauge is the ONE displayed PSL conjugacy. -/
theorem markingOrbit_group_conjugacy
    (rho sigma : BorderedWP.MarkedRepresentation P L)
    (hmark : BorderedWP.MarkingOrbit rho sigma) :
    ∃ q : PSL2,
      (BorderedWP.markedImage rho).val.group.map (MulAut.conj q).toMonoidHom =
        (BorderedWP.markedImage sigma).val.group := by
  obtain ⟨a,_ha,c,hc⟩ := hmark
  exact ⟨c⁻¹, range_conjugacy_of_precomposition rho.val sigma.val a c hc⟩

end WP.V5.ActualCutFibres
