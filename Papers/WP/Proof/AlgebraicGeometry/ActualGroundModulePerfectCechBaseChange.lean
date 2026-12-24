import Papers.WP.Proof.AlgebraicGeometry.ActualGroundModuleCechBaseChange
import Papers.WP.Proof.AlgebraicGeometry.ActualOrderedCechFiniteProjectiveModel

/-! A perfect model supplies the finite positive cohomology hypothesis in
the actual affine-ordered Čech comparison for global sections. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open WP.AlgebraicGeometry.AffineH1

namespace WP.AlgebraicGeometry.MarkedCurves

variable {R : Type} [CommRing R] [IsLocalRing R] {X Y : Scheme.{0}}
private abbrev k := IsLocalRing.ResidueField R

variable {q : X ⟶ Spec (CommRingCat.of R)} {p : Y ⟶ Spec (CommRingCat.of (k (R := R)))}
  {g : Y ⟶ X} (H : IsPullback g p q (Spec.map (CommRingCat.ofHom (algebraMap R (k (R := R))))))
  (M : X.Modules) [M.IsQuasicoherent] (N : Y.Modules)
  (e : (Scheme.Modules.pullback g).obj M ⟶ N) [IsIso e]
  {m : ℕ} (U : Fin m → X.Opens)

private abbrev C := actualFiniteOrderedCechComplex ((affineGroundModuleSheafFunctor q).obj M) U
private abbrev D := actualFiniteOrderedCechComplex ((affineGroundModuleSheafFunctor p).obj N)
  (fun i : Fin m => g ⁻¹ᵁ U i)

include H e
set_option maxHeartbeats 1150000 in
-- The differential comparison takes place on the original dependent affine intersection modules.
/-- For a genuine Cartesian residue base change, a perfect model of the actual
finite affine Čech complex implies that the positive original cohomology
vanishes whenever it vanishes on the original residue complex. -/
theorem actualGroundOrderedCech_positiveFinite_of_finiteProjectiveModel [X.IsSeparated]
    (hAff : ∀ i, IsAffineOpen (U i))
    (hFlat : ∀ j, Module.Flat R ((C (q := q) M U).X j))
    {P : CochainComplex (ModuleCat.{0} R) ℤ}
    (model : P ⟶ (C (q := q) M U).extend ComplexShape.embeddingUpNat) [QuasiIso model]
    (b : ℕ) (hPBound : ∀ n : ℤ, (b : ℤ) ≤ n → Subsingleton (P.X n))
    (hPFinite : ∀ n, Module.Finite R (P.X n))
    (hPProjective : ∀ n, Module.Projective R (P.X n))
    (hExact : actualOrderedCechPositiveExact (D (p := p) (g := g) N U)) :
    ∀ j, Module.Finite R
      ((LinearMap.ker ((C (q := q) M U).d (j + 1) (j + 2)).hom) ⧸
        LinearMap.range (actualCechDifferentialToCycles (C (q := q) M U) j)) := by
  let C₀ := C (q := q) M U
  let D₀ := D (p := p) (g := g) N U
  let u (j : ℕ) := actualGroundPullbackOrderedCechTensor q p g H.w M N e U j
  let δ (j : ℕ) := ((C₀.d j (j + 1)).hom).lTensor (k (R := R))
  have hBij (j : ℕ) : Function.Bijective (u j) := by
    apply actualGroundPullbackOrderedCechTensor_bijective
    intro t
    exact actualGroundPullbackSectionTensor_bijective_of_affine H M N e _
      (IsAffineOpen.iInf (fun i => hAff (t.val i)))
  have hComm (j : ℕ) (x : _) : u (j + 1) (δ j x) = D₀.d j (j + 1) (u j x) :=
    actualGroundPullbackOrderedCechTensor_differential q p g H.w M N e U j x
  have hScalar (j : ℕ) : Function.Exact (δ j) (δ (j + 1)) := by
    intro x
    constructor
    · intro hx
      have hImg : D₀.d (j + 1) (j + 2) (u (j + 1) x) = 0 := by
        rw [← hComm, show δ (j + 1) x = 0 from hx, map_zero]
      obtain ⟨y, hy⟩ := (hExact j _).mp hImg
      obtain ⟨w, hw⟩ := (hBij j).surjective y
      refine ⟨w, (hBij (j + 1)).injective ?_⟩
      rw [show u (j + 1) (δ j w) = _ from hComm j w, hw]
      exact hy
    · rintro ⟨w, rfl⟩
      apply (hBij (j + 2)).injective
      rw [show u (j + 2) (δ (j + 1) (δ j w)) = _ from hComm (j + 1) (δ j w),
        hComm, map_zero]
      exact (hExact j _).mpr ⟨u j w, rfl⟩
  have h := actualOrderedCech_positiveExact_of_finiteProjectiveModel C₀ model (max b m)
    (fun n hn => hPBound n (by omega))
    (fun n hn => actualFiniteOrderedCechComplex_bounded _ U n (by omega))
    hPFinite hPProjective hFlat hScalar
  intro j
  refine ⟨⟨∅, Submodule.eq_top_iff'.mpr ?_⟩⟩
  intro w
  obtain ⟨v, rfl⟩ := (Submodule.Quotient.mk_surjective _ w)
  obtain ⟨x, hx⟩ := (h j v.val).mp v.property
  have hv : Submodule.Quotient.mk v =
      (0 : (LinearMap.ker ((C₀.d (j + 1) (j + 2)).hom)) ⧸
        LinearMap.range (actualCechDifferentialToCycles C₀ j)) := by
    apply (Submodule.Quotient.mk_eq_zero _).mpr
    exact ⟨x, Subtype.ext hx⟩
  rw [hv]
  exact Submodule.zero_mem _

end WP.AlgebraicGeometry.MarkedCurves
