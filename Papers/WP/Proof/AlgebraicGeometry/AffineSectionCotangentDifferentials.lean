import Mathlib.RingTheory.Smooth.StandardSmoothCotangent
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.LinearAlgebra.Dimension.Free

/-! The actual cotangent at an affine section in a smooth relative curve. -/

noncomputable section
set_option autoImplicit false

open TensorProduct KaehlerDifferential

namespace WP.AlgebraicGeometry.MarkedCurves

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S] (ε : S →ₐ[R] R)

/-- The conormal of an actual section of a formally smooth affine morphism
identifies with the relative differential module pulled back to that section. -/
def affineSectionCotangentDifferentials [Algebra.FormallySmooth R S] :
    letI : Algebra S R := ε.toRingHom.toAlgebra
    (RingHom.ker ε.toRingHom).Cotangent ≃ₗ[R] R ⊗[S] Ω[S⁄R] := by
  letI : Algebra S R := ε.toRingHom.toAlgebra
  letI : IsScalarTower R S R := IsScalarTower.of_algebraMap_eq fun r => by
    change r = ε (algebraMap R S r)
    exact (ε.commutes r).symm
  have hε : Function.Surjective (algebraMap S R) :=
    fun r => ⟨algebraMap R S r, ε.commutes r⟩
  let f := kerCotangentToTensor R S R
  have hi : Function.Injective f := by
    obtain ⟨l, hl⟩ := (Algebra.FormallySmooth.iff_split_injection
      (R := R) (P := S) (A := R) hε).mp inferInstance
    exact Function.LeftInverse.injective (fun x => LinearMap.congr_fun hl x)
  have hs : Function.Surjective f := by
    intro y
    change y ∈ LinearMap.range (kerCotangentToTensor R S R)
    rw [range_kerCotangentToTensor R S R hε]
    exact Subsingleton.elim _ _
  exact (LinearEquiv.ofBijective f ⟨hi, hs⟩).restrictScalars R

/-- The intrinsic conormal of a marked section in a relative-dimension-one
standard smooth affine chart is a free module of rank one. -/
theorem affineSectionCotangent_rankOne [Nontrivial S]
    [Algebra.IsStandardSmoothOfRelativeDimension 1 R S] :
    Nonempty (Module.Basis Unit R (RingHom.ker ε.toRingHom).Cotangent) := by
  let : Algebra S R := ε.toRingHom.toAlgebra
  let : IsScalarTower R S R := IsScalarTower.of_algebraMap_eq fun r => by
    change r = ε (algebraMap R S r)
    exact (ε.commutes r).symm
  let : Algebra.IsStandardSmooth R S :=
    Algebra.IsStandardSmoothOfRelativeDimension.isStandardSmooth (n := 1)
  have hr := Algebra.IsStandardSmoothOfRelativeDimension.rank_kaehlerDifferential (R := R) (S := S) 1
  obtain ⟨e⟩ := (Module.nonempty_linearEquiv_iff_rank_eq_one (R := S) (M := Ω[S⁄R])).mpr hr
  let b := (Module.Basis.singleton Unit S).map e
  exact ⟨(b.baseChange R).map (affineSectionCotangentDifferentials ε).symm⟩

end WP.AlgebraicGeometry.MarkedCurves
