import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneChosenGauge
import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneTestGaugeEvaluation

/-! A single regular unit compares the given logarithmic frames on an integral affine chart. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves.Deligne

open WP.Geometry.Prestable WP.Geometry.SectionConormal
open WP.Geometry.IntrinsicConormalMatching.Coherence

namespace Fresh

variable {R : Type} [CommRing R] [Algebra ℂ R] {g n : ℕ}
    {F : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g (n + 1)}
    (h : HasFiniteGeometricAutomorphisms (actualPrestableSelectedMarks Fin.castSuccEmb F))
    (x : TripleFrame F) (y : TripleFrame (old F h))
    (r : unit (Spec (CommRingCat.of R)) ≅ markedCotangent F (Fin.last n))
    (hr : 2 < 2 * g + n)

variable {C D : Type} [CommRing C] [IsLocalRing C] [CommRing D] [IsLocalRing D]
    (f : R →+* C) (u : C →+* D)
local notation "p" => Spec.map (CommRingCat.ofHom f)
local notation "t" => Spec.map (CommRingCat.ofHom u)

variable [IsDomain R]

theorem exists_comparisonUnit :
    ∃ a : Rˣ, ∀ {T : Type} [CommRing T] [IsReduced T] [IsLocalRing T] (φ : R →+* T),
      localGauge h x y r hr φ = Units.map φ.toMonoidHom a :=
  regularUnit (R := R) (fun φ => localGauge h x y r hr φ)
    (fun φ ψ => localGauge_natural h x y r hr φ ψ)

def comparisonUnit : Rˣ := (exists_comparisonUnit h x y r hr).choose

theorem comparisonUnit_at [IsReduced C] [Algebra ℂ C]
    (q : Spec (CommRingCat.of C) ⟶ Spec (CommRingCat.of R))
    (z : Frame (cartesianStableFamily F q) (stableTest h q)) :
    Units.map (Spec.preimage q).hom.toMonoidHom (comparisonUnit h x y r hr) =
      testGauge h q x y r z := by
  let φ := (Spec.preimage q).hom
  have H := (exists_comparisonUnit h x y r hr).choose_spec φ
  have E := testGauge_to h (Spec.map (CommRingCat.ofHom φ)) (𝟙 _) x y r hr q
    (by rw [Category.id_comp]; exact (Spec.map_preimage q).symm)
    (localFrame h hr φ) z
  rw [Spec.preimage_id] at E
  exact H.symm.trans E

end Fresh

end WP.AlgebraicGeometry.MarkedCurves.Deligne
