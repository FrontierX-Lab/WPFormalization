import Papers.WP.Proof.AlgebraicGeometry.ActualStableOnePointFiniteCoefficientFamily
import Papers.WP.Proof.AlgebraicGeometry.ActualStableOnePointWeierstrassZariskiCover

/-! The original stable family has actual affine short charts over any complex coefficient ring. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves

open ActualFiniteCoefficientStage WeierstrassProjective

variable {R : Type} [CommRing R] [Algebra ℂ R]

set_option maxHeartbeats 2200000 in
-- The original finite-stage isomorphism and original principal chart have pasted pullbacks.
/-- The actual marked stable family over an arbitrary complex affine base has
an actual principal short chart through each original base point. -/
theorem exists_actualStableOnePointWeierstrassArbitraryAffineChart
    (F : StableMarkedCurveFamily (Spec (CommRingCat.of R)) 1 1) (x : PrimeSpectrum R) :
    Nonempty (ActualOnePointShortPrincipalChart F x) := by
  obtain ⟨v, G, ⟨M⟩⟩ := exists_actualStableOnePointFiniteCoefficientFamily R F
  let A := affineFiniteCoefficientAlgebra ℂ R v
  let : IsNoetherianRing A := affineFiniteCoefficientAlgebra_isNoetherian ℂ R v
  let : Algebra ℚ A := ((algebraMap ℂ A).comp (algebraMap ℚ ℂ)).toAlgebra
  let φ := algebraMap A R
  let q := baseMap ℂ R v
  let y := PrimeSpectrum.comap φ x
  let c := actualOnePointShortPrincipalChart G y
  let a := c.index.denominator
  let r := φ a
  let i : ActualPrincipalNeighbourhoodIndex x.asIdeal := ⟨r, c.index.notMem⟩
  let S := actualPrincipalNeighbourhoodRing x.asIdeal i
  let d := Spec.map (CommRingCat.ofHom (algebraMap R S))
  let ψ : A →+* S := (algebraMap R S).comp φ
  have hUnit : IsUnit (ψ a) := IsLocalization.Away.algebraMap_isUnit (S := S) r
  let l : c.ring →+* S := IsLocalization.Away.lift (g := ψ) a hUnit
  let : Algebra c.ring S := l.toAlgebra
  have hL : Spec.map (CommRingCat.ofHom (algebraMap c.ring S)) ≫ c.map = d ≫ q := by
    change Spec.map (CommRingCat.ofHom l) ≫ Spec.map (CommRingCat.ofHom (algebraMap A c.ring)) =
      Spec.map (CommRingCat.ofHom (algebraMap R S)) ≫ Spec.map (CommRingCat.ofHom φ)
    rw [← Spec.map_comp, ← Spec.map_comp]
    apply congrArg Spec.map
    apply CommRingCat.hom_ext
    exact IsLocalization.Away.lift_comp a hUnit
  let G' := cartesianStableFamily G q
  let M' : MarkedFamilyIso F.prestable.projection G'.prestable.projection
      F.prestable.marks G'.prestable.marks :=
    M.hom
  let E₁ := M'.cartesian d F.prestable.section_eq G'.prestable.section_eq
  let E₂ := iteratedCartesianMarkedIso G.prestable.projection q d G.prestable.marks
    G.prestable.section_eq
  let E₃ := c.restrictMarkedIso (d ≫ q) hL
  let E := E₁.trans (E₂.trans E₃)
  exact ⟨⟨i, l c.A, l c.B, E.iso, E.hom_over, E.marks 0,
    c.punctured.imp (IsUnit.map l) (IsUnit.map l)⟩⟩

/-- The original arbitrary affine base has a true scheme-theoretic cover
by original marked short Weierstrass families. -/
def actualStableOnePointWeierstrassArbitraryAffineCover
    (F : StableMarkedCurveFamily (Spec (CommRingCat.of R)) 1 1) :
    (Spec (CommRingCat.of R)).OpenCover := by
  let c (x : PrimeSpectrum R) :=
    (exists_actualStableOnePointWeierstrassArbitraryAffineChart F x).some
  refine {
    I₀ := PrimeSpectrum R
    X := fun x => Spec (CommRingCat.of (c x).ring)
    f := fun x => (c x).map
    mem₀ := ?_ }
  rw [Scheme.presieve₀_mem_precoverage_iff]
  exact ⟨fun x => ⟨x, (c x).covers⟩, inferInstance⟩

/-- The original arbitrary affine chart cover has a finite subcover by the
same actual marked principal short model charts. -/
theorem exists_actualStableOnePointWeierstrassArbitraryAffineFiniteCover
    (F : StableMarkedCurveFamily (Spec (CommRingCat.of R)) 1 1) :
    ∃ (J : Type) (_ : Finite J) (x : J → PrimeSpectrum R)
      (c : ∀ j, ActualOnePointShortPrincipalChart F (x j)),
      ∀ y : PrimeSpectrum R, ∃ j, y ∈ Set.range (c j).map := by
  let c (x : PrimeSpectrum R) :=
    (exists_actualStableOnePointWeierstrassArbitraryAffineChart F x).some
  let U := actualStableOnePointWeierstrassArbitraryAffineCover F
  refine ⟨U.finiteSubcover.I₀, inferInstance, fun j => U.idx j.val, fun j => c (U.idx j.val), ?_⟩
  intro y
  let j := U.finiteSubcover.idx y
  refine ⟨j, ?_⟩
  change y ∈ Set.range (U.finiteSubcover.f j)
  exact U.finiteSubcover.covers y

end WP.AlgebraicGeometry.MarkedCurves
