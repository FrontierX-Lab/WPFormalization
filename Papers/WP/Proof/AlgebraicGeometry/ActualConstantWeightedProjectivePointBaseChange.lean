import Papers.WP.Proof.AlgebraicGeometry.ActualWeightedProjectiveChartPointScalars
import Papers.WP.Proof.AlgebraicGeometry.ActualWeightedProjectiveScalarTower
import Papers.WP.Proof.AlgebraicGeometry.ActualConstantSchemeMorphismBaseChange

/-! A literal evaluated projective point extends in the original Cartesian scheme. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial
open WP.AlgebraicGeometry

namespace WP.AlgebraicGeometry.MarkedCurves

variable {K D L T ι : Type} [CommRing K] [CommRing D] [CommRing L] [CommRing T]
    [Algebra K D] [Algebra K L] [Algebra K T] (d : ℕ)

private abbrev W (R : Type) [CommRing R] := weightedHomogeneousSubmodule R (fun _ : ι => d)
local instance constantWeightedEvaluatedPointGrading (R : Type) [CommRing R] :
    GradedAlgebra (W (ι := ι) d R) :=
  weightedGradedAlgebra _ _
local notation "π[" R "]" => gradedProjToCoefficients (W (ι := ι) d R)

variable {X : Scheme.{0}} (q : X ⟶ Spec (CommRingCat.of K))

private theorem test_over {S : Type} [CommRing S] [Algebra K S] (f : S →ₐ[K] T) :
    Spec.map (CommRingCat.ofHom f.toRingHom) ≫ Spec.algebraMap K S = Spec.algebraMap K T := by
  rw [← Spec.map_comp]
  apply congrArg Spec.map
  exact CommRingCat.hom_ext (RingHom.ext f.commutes)

/-- Extend an evaluated point of the original curve into the literal Cartesian curve. -/
def actualConstantSchemeLiftEvaluatedPoint (x : D →ₐ[K] T) (k : L →ₐ[K] T)
    (z : Spec (CommRingCat.of L) ⟶ X) (hz : z ≫ q = Spec.algebraMap K L) :
    Spec (CommRingCat.of T) ⟶ pullback (Spec.algebraMap K D) q :=
  pullback.lift (Spec.map (CommRingCat.ofHom x.toRingHom))
    (Spec.map (CommRingCat.ofHom k.toRingHom) ≫ z) (by
      rw [test_over x, Category.assoc, hz, test_over k])

set_option maxHeartbeats 1450000 in
-- Compare the two projections to the coefficient base and the original projective scheme.
/-- The extension of an actual curve point reads as the same chart coordinates
after coefficient change in the original weighted projective space. -/
theorem actualConstantSchemeLiftEvaluatedPoint_projective
    (x : D →ₐ[K] T) (k : L →ₐ[K] T) (i : X ⟶ Proj (W (ι := ι) d K))
    (hi : i ≫ π[K] = q) (z : Spec (CommRingCat.of L) ⟶ X)
    (hz : z ≫ q = Spec.algebraMap K L)
    (v : ι → L) (j : ι) (hv : IsUnit (v j)) (hd : 0 < d)
    (he : z ≫ i = actualWeightedProjectiveChartPoint (R := K) d v
      (show IsUnit (aeval v (MvPolynomial.X j)) by rwa [aeval_X])
      (isWeightedHomogeneous_X K (fun _ : ι => d) j) hd) :
    let : Algebra D T := x.toRingHom.toAlgebra
    actualConstantSchemeLiftEvaluatedPoint q x k z hz ≫
      actualConstantSchemeMorphism (D := D) i hi =
      actualWeightedProjectiveChartPoint (R := D) d (fun l => k (v l))
        (show IsUnit (aeval (fun l => k (v l)) (MvPolynomial.X j)) by rw [aeval_X]; exact hv.map k)
        (isWeightedHomogeneous_X D (fun _ : ι => d) j) hd ≫
      (actualWeightedProjectiveCartesianModel (R := K) (S := D) (fun _ : ι => d)).hom := by
  let : Algebra D T := x.toRingHom.toAlgebra
  let : IsScalarTower K D T := IsScalarTower.of_algebraMap_eq fun r => (x.commutes r).symm
  let t := actualConstantSchemeLiftEvaluatedPoint q x k z hz
  let e := actualWeightedProjectiveCartesianModel (R := K) (S := D) (fun _ : ι => d)
  have hUnit : IsUnit (aeval (R := D) (fun l => k (v l)) (MvPolynomial.X j)) := by
    rw [aeval_X]
    exact hv.map k
  let m := actualWeightedProjectiveChartPoint (R := D) d (fun l => k (v l)) hUnit
    (isWeightedHomogeneous_X D (fun _ : ι => d) j) hd
  have hOver : m ≫ π[D] = Spec.algebraMap D T :=
    actualProjEvaluatedChartPoint_over (aeval (R := D) (fun l => k (v l)))
      hUnit (isWeightedHomogeneous_X D (fun _ : ι => d) j) hd
  change t ≫ actualConstantSchemeMorphism (D := D) i hi = m ≫ e.hom
  apply pullback.hom_ext
  · simp only [Category.assoc, actualConstantSchemeMorphism_fst,
      t, actualConstantSchemeLiftEvaluatedPoint, pullback.lift_fst, e,
      actualWeightedProjectiveCartesianModel_hom_fst, hOver]; rfl
  · have ht : t ≫ pullback.snd (Spec.algebraMap K D) q =
        Spec.map (CommRingCat.ofHom k.toRingHom) ≫ z :=
      pullback.lift_snd _ _ _
    have hm : e.hom ≫ pullback.snd (Spec.algebraMap K D) (π[K]) =
        actualWeightedProjectiveScalarMap K D (fun _ : ι => d) :=
      actualWeightedProjectiveCartesianModel_hom_snd (fun _ : ι => d)
    change (t ≫ actualConstantSchemeMorphism (D := D) i hi) ≫
        pullback.snd (Spec.algebraMap K D) (π[K]) =
      (m ≫ e.hom) ≫ pullback.snd (Spec.algebraMap K D) (π[K])
    rw [Category.assoc, actualConstantSchemeMorphism_snd, ← Category.assoc, ht,
      Category.assoc, he, actualWeightedProjectiveChartPoint_precomp d k v j hv hd,
      Category.assoc, hm]
    exact (actualWeightedProjectiveChartPoint_scalar (R := K) (S := D) d
      (fun l => k (v l)) j (hv.map k) hd).symm

end WP.AlgebraicGeometry.MarkedCurves
