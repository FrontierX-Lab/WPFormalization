import Papers.WP.Proof.Local.CuspLabels.Reindex
import Papers.WP.Proof.Local.WeilPetersson.ReferencePants
import Papers.WP.Proof.Local.BorderedWP.Representations

/-! Relabel the REFERENCE peripheral catalogue, then return the SAME actual
holonomy on the original reference labels. No G-moduli permutation is assumed. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace WP.V5.CutComponentFamily
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.FN WP.V5.Local.CuspLabels
open WP.V5.Local.BorderedWP

/-- Pants geometry is unchanged under a bijection of its peripheral labels. -/
def reindexReferencePants {R:CofiniteSurfaceGroup} {a b g:ℕ}
    (P:PeripheralSystem R.val b) (e:Fin a≃Fin b) (pants:ReferencePants R P g) :
    ReferencePants R (reindexPeripheral P e) g := by
  have he:a=b:=by simpa using Nat.card_congr e
  subst b
  exact ⟨pants.stable,pants.axis,pants.simple,pants.disjoint,pants.componentCount,
    pants.componentTopology,pants.sides,pants.presentation⟩

/-- This is exact membership in the ORIGINAL labelled holonomy slice; it
changes no representation, topology, measurable space, metric or WP measure. -/
theorem unindexMixedAdmissible {R:CofiniteSurfaceGroup} {a b:ℕ}
    (P:PeripheralSystem R.val b) (e:Fin a≃Fin b) (L:Fin b→ℝ) (rho:FN.Representation R)
    (h:MixedAdmissible (reindexPeripheral P e) (L∘e) rho) : MixedAdmissible P L rho where
  nonnegative i:=by simpa only [Function.comp_apply,Equiv.apply_symm_apply] using h.nonnegative (e.symm i)
  faithful:=h.faithful
  discrete:=h.discrete
  torsionFree:=h.torsionFree
  marking:=h.marking
  cusps c:=by
    rw [h.cusps c]
    constructor
    · rintro ⟨i,d,m,hL,hm,hc⟩
      exact ⟨e i,d,m,hL,hm,hc⟩
    · rintro ⟨i,d,m,hL,hm,hc⟩
      refine ⟨e.symm i,d,m,?_,hm,?_⟩
      · simpa only [Function.comp_apply,Equiv.apply_symm_apply] using hL
      · simpa only [reindexPeripheral,Equiv.apply_symm_apply] using hc
  boundary_axial i hi:=by
    simpa only [reindexPeripheral,Equiv.apply_symm_apply] using
      h.boundary_axial (e.symm i) (by simpa only [Function.comp_apply,Equiv.apply_symm_apply] using hi)
  boundary_length i hi:=by
    simpa only [reindexPeripheral,Function.comp_apply,Equiv.apply_symm_apply] using
      h.boundary_length (e.symm i) (by simpa only [Function.comp_apply,Equiv.apply_symm_apply] using hi)
  boundary_frontier i hi:=by
    simpa only [reindexPeripheral,Equiv.apply_symm_apply] using
      h.boundary_frontier (e.symm i) (by simpa only [Function.comp_apply,Equiv.apply_symm_apply] using hi)
  core_interior_nonempty:=h.core_interior_nonempty
  core_finite:=h.core_finite

def unindexMarked {R:CofiniteSurfaceGroup} {a b:ℕ}
    (P:PeripheralSystem R.val b) (e:Fin a≃Fin b) (L:Fin b→ℝ)
    (rho:MarkedRepresentation (reindexPeripheral P e) (L∘e)) : MarkedRepresentation P L :=
  ⟨rho.val,unindexMixedAdmissible P e L rho.val rho.property⟩
end WP.V5.CutComponentFamily
