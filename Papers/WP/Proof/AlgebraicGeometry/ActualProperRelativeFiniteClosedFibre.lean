import Papers.WP.Proof.AlgebraicGeometry.ActualProperResidueCoverWindow
import Papers.WP.Proof.AlgebraicGeometry.ActualRelativeFibreRestrictIso

/-! Finiteness on the actual closed fibre of a proper relative morphism. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry

variable {R : Type} [CommRing R] [IsLocalRing R] {X Y : Scheme.{0}}

private theorem quasiFiniteAt_of_actualClosedFibre_finite {T : Scheme.{0}} (f : X ⟶ Y)
    (q : Y ⟶ Spec (CommRingCat.of R)) [LocallyOfFiniteType f]
    (v : T ⟶ Spec (CommRingCat.of R)) (z : T) (hz : v z = IsLocalRing.closedPoint R)
    (h : IsFinite (actualBaseChangedRelativeMap f q v))
    {x : X} (hx : x ∈ Set.range ((f ≫ q).fiberι (IsLocalRing.closedPoint R))) :
    f.QuasiFiniteAt x := by
  let b := actualBaseChangedRelativeMap f q v
  let : IsFinite b := h
  let j := pullback.fst q v
  let i := pullback.fst (f ≫ q) v
  have H : IsPullback b i j f := isPullback_actualBaseChangedRelativeMap f q v
  have hx' : q (f x) = v z := by
    rw [(f ≫ q).range_fiberι] at hx
    have hxs : q (f x) = IsLocalRing.closedPoint R := hx
    exact hxs.trans hz.symm
  obtain ⟨y, hy, _⟩ :=
    Scheme.exists_preimage_of_isPullback (IsPullback.of_hasPullback q v) (f x) z hx'
  have hyj : j y = f x := hy
  have hImage : i '' (b ⁻¹' {y}) = f ⁻¹' {f x} := calc
    _ = f ⁻¹' (j '' {y}) := Scheme.image_preimage_eq_of_isPullback H {y}
    _ = _ := by rw [Set.image_singleton, hyj]
  have hFinite : (f ⁻¹' {f x}).Finite := by
    rw [← hImage]
    exact (b.finite_preimage_singleton y).image i
  let : Finite (f.fiber (f x)) := (f.fiberHomeo (f x)).finite_iff.mpr hFinite
  exact Scheme.Hom.quasiFiniteAt_iff_isOpen_singleton_asFiber.mpr (isOpen_discrete _)

/-- A proper relative map over a local ring is finite if its pullback to any base mapping
to the original closed point is finite. In particular this tests the actual geometric fibre. -/
theorem actualProperRelativeMap_isFinite_of_localClosedFibreBaseChange {T X Y : Scheme.{0}}
    (f : X ⟶ Y) (q : Y ⟶ Spec (CommRingCat.of R)) [IsProper (f ≫ q)] [IsSeparated q]
    (v : T ⟶ Spec (CommRingCat.of R)) (z : T) (hz : v z = IsLocalRing.closedPoint R)
    (h : IsFinite (actualBaseChangedRelativeMap f q v)) : IsFinite f := by
  let : IsProper f := IsProper.of_comp f q
  have hFibre : Set.range ((f ≫ q).fiberι (IsLocalRing.closedPoint R)) ⊆ f.quasiFiniteLocus :=
    fun _ hx => f.mem_quasiFiniteLocus.mpr
      (quasiFiniteAt_of_actualClosedFibre_finite f q v z hz h hx)
  obtain ⟨V, hV, hLocus⟩ := actualProper_residueFibre_open_neighbourhood
    (f ≫ q) (IsLocalRing.closedPoint R) _ hFibre
  have hTop : V = ⊤ := IsLocalRing.closed_point_mem_iff.mp hV
  rw [hTop, Scheme.Hom.preimage_top] at hLocus
  let : LocallyQuasiFinite f := (Scheme.Hom.quasiFiniteLocus_eq_top_iff f).mp (top_le_iff.mp hLocus)
  exact IsFinite.of_isProper_of_locallyQuasiFinite f

end WP.AlgebraicGeometry
