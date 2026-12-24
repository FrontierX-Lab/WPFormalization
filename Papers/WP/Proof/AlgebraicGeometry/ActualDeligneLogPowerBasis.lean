import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneProjectionColumns
import Papers.WP.Proof.AlgebraicGeometry.ActualStablePowerMatrixTransport

/-! Sections of the stable logarithmic power under unrestricted affine change of scalars. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.AlgebraicGeometry.MarkedCurves.ArbitraryLogarithmic

namespace WP.AlgebraicGeometry.MarkedCurves.Deligne

variable {R T D : Type} [CommRing R] [CommRing T] [CommRing D]
variable {S W : Scheme.{0}} {g n d r : ℕ}

structure SectionBasis (F : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g n) (d r : ℕ) where
  val : Fin r → ringOf F
  independent : LinearIndependent R val
  span : Submodule.span R (Set.range val) = actualStablePowerPiece F d

variable {F G H : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g n}

theorem SectionBasis.mem (b : SectionBasis F d r) (i : Fin r) :
    b.val i ∈ actualStablePowerPiece F d := by
  rw [← b.span]
  exact Submodule.subset_span (Set.mem_range_self _)

theorem forward_mem (a : F ≅ G) (x : ringOf F) :
    forward a x ∈ actualStablePowerPiece G d ↔ x ∈ actualStablePowerPiece F d := by
  rw [← marked_map]
  exact actualStableLogarithmicSectionAlgebra_familyIso_arbitraryBase_mem_grade a.inv
    (actualStableLogarithmicFiniteFrames_arbitraryBase F)
    (actualStableLogarithmicFiniteFrames_arbitraryBase G) d x

def SectionBasis.move (b : SectionBasis F d r) (a : F ≅ G) : SectionBasis G d r where
  val i := forward a (b.val i)
  independent := by
    rw [← marked_map]
    exact b.independent.map' (marked a).toLinearMap (LinearMap.ker_eq_bot.mpr (marked a).injective)
  span := by
    have h : (actualStablePowerPiece F d).map (marked a).toLinearMap =
        actualStablePowerPiece G d := by
      ext y
      obtain ⟨x,rfl⟩ := (marked a).surjective y
      rw [Submodule.mem_map]
      have h := forward_mem (d := d) a x
      rw [← marked_map] at h
      exact ⟨fun ⟨z,hz,he⟩ => h.mpr ((marked a).injective he ▸ hz),
        fun h' => ⟨x,h.mp h',rfl⟩⟩
    rw [← b.span, Submodule.map_span, ← Set.range_comp] at h
    rw [← marked_map]
    exact h


end WP.AlgebraicGeometry.MarkedCurves.Deligne
