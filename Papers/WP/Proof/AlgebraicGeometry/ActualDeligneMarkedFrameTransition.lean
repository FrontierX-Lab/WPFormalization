import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneMarkedFrameScalarCoefficient

/-! Comparison with the pullback coefficient for any chosen cotangent frames. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves.Deligne

open WP.Geometry.ModuleHomSheaf.Pullback WP.Geometry.SectionConormal
open WP.Geometry.SectionConormal.Comparison
open WP.Geometry.IntrinsicConormalMatching.Coherence Sections

namespace Fresh

variable {R D : Type} [CommRing R] [CommRing D] {g n : ℕ}
    (F : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g (n + 1))
    (h : HasFiniteGeometricAutomorphisms (actualPrestableSelectedMarks Fin.castSuccEmb F))
    (G : StableMarkedCurveFamily (Spec (CommRingCat.of D)) g (n + 1))
    (k : HasFiniteGeometricAutomorphisms (actualPrestableSelectedMarks Fin.castSuccEmb G))

namespace Transport

variable {F h G k} (a : Transport F h G k) (x : Chart F h) (y : Chart G k)

local notation "S" => Spec (CommRingCat.of R)
local notation "T" => Spec (CommRingCat.of D)
local notation "Ψ" => markedCotangent
local notation "i" => Fin.last n

theorem psi_transport (t : T ⟶ S) (he : last G ≫ a.f = t ≫ last F)
    (b : (Scheme.Modules.pullback t).obj (Ψ F i) ≅ Ψ G i)
    (hb : b.hom = conormalMap (last F) (last G) a.f t he)
    (u : unit S ≅ Ψ F i) (v : unit T ≅ Ψ G i) :
    Units.map (Spec.preimage t).hom.toMonoidHom (x.psiUnit u) * a.p x y =
      Units.map (Scheme.ΓSpecIso (CommRingCat.of D)).hom.hom.toMonoidHom
        (unitIsoCoefficient (framePullback t u ≪≫ b ≪≫ v.symm)) * y.psiUnit v := by
  let z := x.psiFrame.symm 1
  have hz : z = x.psiRead.symm 1 := by
    apply x.psiRead.injective
    rw [Equiv.apply_symm_apply]
    change (Scheme.ΓSpecIso (CommRingCat.of R)).hom (x.psiFrame (x.psiFrame.symm 1)) = 1
    rw [LinearEquiv.apply_symm_apply, map_one]
  have hp := a.conormal_factor x y t he
  rw [← hb, ← hz] at hp
  have hw := vector_transport t b u v x.psiFrame y.psiFrame z (x.psiFrame.apply_symm_apply _)
  apply Units.ext
  rw [Units.val_mul, ← hp]
  exact hw

end Transport

end Fresh

end WP.AlgebraicGeometry.MarkedCurves.Deligne
