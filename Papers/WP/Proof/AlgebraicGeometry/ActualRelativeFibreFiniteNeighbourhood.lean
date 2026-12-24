import Papers.WP.Proof.AlgebraicGeometry.ActualProperResidueCoverWindow
import Papers.WP.Proof.AlgebraicGeometry.ActualRelativeFibreFinite

/-! A genuine morphism that is injective on a proper residue fibre becomes finite near its base. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry

/-- Properness and injectivity on one actual relative fibre suffice for finiteness
on the inverse image of a neighbourhood of the corresponding base point. -/
theorem exists_isFinite_near_actual_relativeFibre_of_injOn
    {X Y S : Scheme.{0}} (f : X ⟶ Y) (g : Y ⟶ S) [IsProper (f ≫ g)] [IsSeparated g]
    (s : S) (h : Set.InjOn f (Set.range ((f ≫ g).fiberι s))) :
    ∃ V : S.Opens, s ∈ V ∧ IsFinite (f ∣_ (g ⁻¹ᵁ V)) := by
  let q := f ≫ g
  let : IsProper f := IsProper.of_comp f g
  have hlocus : Set.range (q.fiberι s) ⊆ f.quasiFiniteLocus := by
    intro x hx
    apply f.mem_quasiFiniteLocus.mpr
    have hsub : f ⁻¹' {f x} ⊆ {x} := by
      intro x' hx'
      change f x' = f x at hx'
      have hq : q x' = q x := congrArg g hx'
      have hxS : x ∈ q ⁻¹' ({s} : Set S) := by
        rw [← q.range_fiberι]
        exact hx
      have hx'S : x' ∈ Set.range (q.fiberι s) := by
        rw [q.range_fiberι]
        change q x' ∈ ({s} : Set S)
        rwa [hq]
      exact h hx'S hx hx'
    have hfin : (f ⁻¹' {f x}).Finite := (Set.finite_singleton x).subset hsub
    let : Finite (f.fiber (f x)) := (f.fiberHomeo (f x)).finite_iff.mpr hfin
    exact Scheme.Hom.quasiFiniteAt_iff_isOpen_singleton_asFiber.mpr (isOpen_discrete _)
  obtain ⟨V,hs,hV⟩ := actualProper_residueFibre_open_neighbourhood q s _ hlocus
  refine ⟨V,hs,?_⟩
  suffices LocallyQuasiFinite (f ∣_ (g ⁻¹ᵁ V)) from .of_isProper_of_locallyQuasiFinite _
  rw [← Scheme.Hom.quasiFiniteLocus_eq_top_iff]
  ext x
  have hqV : q ((f ⁻¹ᵁ (g ⁻¹ᵁ V)).ι x) ∈ V := x.prop
  have hx : f.QuasiFiniteAt ((f ⁻¹ᵁ (g ⁻¹ᵁ V)).ι x) := f.mem_quasiFiniteLocus.mp (hV hqV)
  rw [← Scheme.Hom.quasiFiniteAt_comp_iff_of_isOpenImmersion, ← morphismRestrict_ι,
    Scheme.Hom.quasiFiniteAt_comp_iff] at hx
  simpa

/-- One literal relative residue-fibre isomorphism yields a finite original map
on the inverse image of a genuine base neighbourhood. -/
theorem exists_isFinite_near_actual_relativeFibre_of_iso
    {X Y S : Scheme.{0}} (f : X ⟶ Y) (g : Y ⟶ S) [IsProper (f ≫ g)] [IsSeparated g]
    (s : S) (hs : IsIso (actualRelativeFibreMap f (rfl : f ≫ g = f ≫ g) s)) :
    ∃ V : S.Opens, s ∈ V ∧ IsFinite (f ∣_ (g ⁻¹ᵁ V)) := by
  apply exists_isFinite_near_actual_relativeFibre_of_injOn f g s
  intro x hx y hy he
  obtain ⟨a,rfl⟩ := hx
  obtain ⟨b,rfl⟩ := hy
  let k := actualRelativeFibreMap f (rfl : f ≫ g = f ≫ g) s
  let : IsIso k := hs
  have hc (z : (f ≫ g).fiber s) : g.fiberι s (k z) = f ((f ≫ g).fiberι s z) := by
    rw [← Scheme.Hom.comp_apply, actualRelativeFibreMap_ι, Scheme.Hom.comp_apply]
  have hab := k.homeomorph.injective ((g.fiberι s).isEmbedding.injective
    ((hc a).trans (he.trans (hc b).symm)))
  exact congrArg ((f ≫ g).fiberι s) hab

end WP.AlgebraicGeometry
