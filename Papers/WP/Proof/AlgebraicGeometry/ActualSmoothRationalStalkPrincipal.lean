import Papers.WP.Proof.AlgebraicGeometry.ActualAffineClosedPointEvaluation
import Papers.WP.Proof.AlgebraicGeometry.ActualSmoothLineMarkedIdeal
import Papers.WP.Proof.AlgebraicGeometry.RelativeFibreStalk
import Mathlib.RingTheory.Localization.AtPrime.Basic

/-! The actual local ring at a rational point on an original smooth
relative-dimension-one chart has its genuine principal maximal ideal. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory IsLocalRing TopologicalSpace Opposite
open WP.AlgebraicGeometry.CurveGenus WP.Geometry.Prestable

namespace WP.AlgebraicGeometry

variable {K R : Type} [Field K] [CommRing R] [Algebra K R]

local instance (ε : R →ₐ[K] K) : (RingHom.ker ε.toRingHom).IsPrime :=
  RingHom.ker_isPrime ε.toRingHom

set_option maxHeartbeats 1400000 in
-- The actual localization map transports the principal original section ideal to the stalk.
/-- The actual standard-smooth line stalk at a rational point has a
principal maximal ideal. -/
theorem actualStandardSmoothLineLocalization_maximalIdeal_isPrincipal
    [Algebra.IsStandardSmoothOfRelativeDimension 1 K R]
    (ε : R →ₐ[K] K) (S : Type) [CommRing S] [Algebra R S] [IsLocalRing S]
    [IsLocalization.AtPrime S (RingHom.ker ε.toRingHom)] : (maximalIdeal S).IsPrincipal := by
  let m := RingHom.ker ε.toRingHom
  obtain ⟨d, hd, ε', hε', u, hu, -⟩ :=
    actualStandardSmoothLineMarkedIdeal_regularPrincipal_over_any_base ε
  let T := Localization.Away d
  have hd₀ : d ∈ m.primeCompl := by
    change ε d ≠ 0
    rw [hd]
    exact one_ne_zero
  have hdUnit : IsUnit (algebraMap R S d) :=
    (IsLocalization.AtPrime.isUnit_to_map_iff S m d).mpr hd₀
  let j : T →+* S := IsLocalization.Away.lift d hdUnit
  have hComap : (RingHom.ker ε'.toRingHom).under R = m := by
    ext r
    change ε' (algebraMap R T r) = 0 ↔ ε r = 0
    rw [hε']
  have hIdeal : m.map (algebraMap R T) = Ideal.span {u} := by
    rw [← hComap, IsLocalization.map_under (M := Submonoid.powers d), hu]
  have hb : j.comp (algebraMap R T) = algebraMap R S := IsLocalization.Away.lift_comp _ _
  refine ⟨j u, ?_⟩
  rw [← IsLocalization.AtPrime.map_eq_maximalIdeal m S, ← hb, ← Ideal.map_map, hIdeal,
    Ideal.map_span, Set.image_singleton]

namespace MarkedCurves

variable {K : Type} [Field K] [IsAlgClosed K] {X : Scheme.{0}}

set_option maxHeartbeats 1900000 in
-- The actual standard-smooth ring, its rational evaluation, and its original germ are retained.
private theorem actualSmoothLine_stalk_maximalIdeal_isPrincipal
    (q : X ⟶ Spec (CommRingCat.of K)) [SmoothOfRelativeDimension 1 q]
    (x : X) (hx : IsClosed ({x} : Set X)) : (maximalIdeal (X.presheaf.stalk x)).IsPrincipal := by
  let : Smooth q := SmoothOfRelativeDimension.smooth 1 q
  obtain ⟨V, _, U, hU, hxU, hVU, hStd⟩ :=
    SmoothOfRelativeDimension.exists_isStandardSmoothOfRelativeDimension (n := 1) (f := q) x
  have hTop : V = ⊤ := top_unique fun z _ => Subsingleton.elim (q x) z ▸ hVU hxU
  subst V
  let A := Γ(X, U)
  let : Algebra K A := actualOpenGroundAlgebra q U
  have hC : algebraMap K A = (affineGroundConstants q U).hom := by
    have h : (WP.Geometry.GroundSections.constants q ≫
        X.presheaf.map (homOfLE (show U ≤ ⊤ from le_top)).op) = affineGroundConstants q U :=
      Category.assoc _ _ _
    exact congrArg (fun v : CommRingCat.of K ⟶ A => v.hom) h
  let : Algebra.IsStandardSmoothOfRelativeDimension 1 K A := by
    apply (RingHom.isStandardSmoothOfRelativeDimension_algebraMap (n := 1)).mp
    rw [hC]
    exact (RingHom.isStandardSmoothOfRelativeDimension_respectsIso (n := 1)).right
      (q.appLE ⊤ U hVU).hom (Scheme.ΓSpecIso (CommRingCat.of K)).symm.commRingCatIsoToRingEquiv hStd
  obtain ⟨ε, hKer⟩ := exists_actualAffineClosedPointEvaluation q U hU ⟨x, hxU⟩ hx
  let S := X.presheaf.stalk x
  let : Algebra A S := (X.presheaf.germ U x hxU).hom.toAlgebra
  let m := RingHom.ker ε.toRingHom
  let : m.IsPrime := RingHom.ker_isPrime ε.toRingHom
  let : IsLocalization.AtPrime S m := by
    have hCompl : m.primeCompl = (hU.primeIdealOf ⟨x, hxU⟩).asIdeal.primeCompl := by
      ext r
      change r ∉ m ↔ r ∉ (hU.primeIdealOf ⟨x, hxU⟩).asIdeal
      rw [show m = (hU.primeIdealOf ⟨x, hxU⟩).asIdeal from hKer]
    change IsLocalization m.primeCompl S
    rw [hCompl]
    exact hU.isLocalization_stalk ⟨x, hxU⟩
  exact actualStandardSmoothLineLocalization_maximalIdeal_isPrincipal ε S

/-- At an actual closed smooth-line point, the original stalk has a
principal maximal ideal. -/
theorem actualSmoothAt_closedPoint_maximalIdeal_isPrincipal
    (q : X ⟶ Spec (CommRingCat.of K)) (x : X) (hx : IsClosed ({x} : Set X))
    (hs : SmoothAt q x) : (maximalIdeal (X.presheaf.stalk x)).IsPrincipal := by
  obtain ⟨U, j, hj, y, rfl, hs⟩ := hs
  let := hj
  let := hs
  have hy : IsClosed ({y} : Set U) := by
    have hPre : {y} = j ⁻¹' ({j y} : Set X) := by
      ext z
      exact j.isOpenEmbedding.injective.eq_iff.symm
    rw [hPre]
    exact hx.preimage j.continuous
  obtain ⟨u, hu⟩ := actualSmoothLine_stalk_maximalIdeal_isPrincipal (j ≫ q) y hy
  let e := (asIso (j.stalkMap y)).commRingCatIsoToRingEquiv
  refine ⟨e.symm u, ?_⟩
  change maximalIdeal (X.presheaf.stalk (j y)) = Ideal.span {e.symm u}
  rw [← map_ringEquiv_maximalIdeal e.symm]
  rw [hu, Ideal.map_span, Set.image_singleton]

/-- The original projection fibres through actual smooth-line closed
points retain principal maximal ideals. -/
theorem actualProjectionSmoothAtFibre_maximalIdeal_isPrincipal
    {Y : Scheme.{0}} (E : X ⟶ Y) (q : X ⟶ Spec (CommRingCat.of K))
    (x : X) (hx : IsClosed ({x} : Set X)) (hs : SmoothAt q x) :
    (maximalIdeal ((E.fiber (E x)).presheaf.stalk (E.asFiber x))).IsPrincipal := by
  obtain ⟨u, hu⟩ := actualSmoothAt_closedPoint_maximalIdeal_isPrincipal q x hx hs
  let ρ := (relativeFibreStalkMap E x).hom
  refine ⟨ρ u, ?_⟩
  change maximalIdeal ((E.fiber (E x)).presheaf.stalk (E.asFiber x)) = Ideal.span {ρ u}
  rw [← map_maximalIdeal_of_surjective ρ (relativeFibreStalkMap_surjective E x), hu,
    Ideal.map_span, Set.image_singleton]

end MarkedCurves

end WP.AlgebraicGeometry
