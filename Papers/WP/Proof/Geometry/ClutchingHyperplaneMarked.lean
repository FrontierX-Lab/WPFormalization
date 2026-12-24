import Papers.WP.Proof.Geometry.ClutchingHyperplaneHomeomorph
import Papers.WP.Proof.Geometry.FourPointCotangentHyperplane

noncomputable section
namespace WP.Geometry.ComplexClutching
open ProjectiveNodal ProjectiveLineBundle Bundle

def clutchingMarkedCotangentFiberEquiv (a : Fin 4) (b : PLine) :
    IdentityClutchingFiber b ≃L[ℂ] MarkedCotangent a b :=
  (clutchingHyperplaneFiberEquiv b).trans (markedCotangentHyperplaneFiberEquiv a b).symm

/-- The same actual core bundle identifies with each of the four already constructed
marked relative cotangent bundles, through their actual identification with O(1). -/
def clutchingMarkedCotangentHomeomorph (a : Fin 4) :
    IdentityClutchingTotal ≃ₜ MarkedCotangentTotal a :=
  clutchingHyperplaneHomeomorph.trans (markedCotangentHyperplaneHomeomorph a).symm

theorem clutchingMarkedCotangentHomeomorph_fiber (a : Fin 4) (b : PLine)
    (v : IdentityClutchingFiber b) :
    clutchingMarkedCotangentHomeomorph a ⟨b,v⟩=
      ⟨b,clutchingMarkedCotangentFiberEquiv a b v⟩ := rfl

theorem clutchingMarkedCotangentHomeomorph_symm_fiber (a : Fin 4) (b : PLine)
    (v : MarkedCotangent a b) :
    (clutchingMarkedCotangentHomeomorph a).symm ⟨b,v⟩=
      ⟨b,(clutchingMarkedCotangentFiberEquiv a b).symm v⟩ := rfl

theorem clutchingMarkedCotangentHomeomorph_proj (a : Fin 4) (p : IdentityClutchingTotal) :
    (clutchingMarkedCotangentHomeomorph a p).proj=p.proj := rfl

theorem clutchingMarkedCotangentHomeomorph_symm_proj (a : Fin 4) (p : MarkedCotangentTotal a) :
    ((clutchingMarkedCotangentHomeomorph a).symm p).proj=p.proj := rfl

theorem clutchingMarkedCotangent_triangle (a : Fin 4) (p : IdentityClutchingTotal) :
    markedCotangentHyperplaneHomeomorph a (clutchingMarkedCotangentHomeomorph a p)=
      clutchingHyperplaneHomeomorph p :=
  (markedCotangentHyperplaneHomeomorph a).apply_symm_apply _

theorem clutchingMarkedCotangentFiber_triangle (a : Fin 4) (b : PLine)
    (v : IdentityClutchingFiber b) :
    markedCotangentHyperplaneFiberEquiv a b (clutchingMarkedCotangentFiberEquiv a b v)=
      clutchingHyperplaneFiberEquiv b v :=
  (markedCotangentHyperplaneFiberEquiv a b).apply_symm_apply _

end WP.Geometry.ComplexClutching
