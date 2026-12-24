import Papers.WP.Proof.AlgebraicGeometry.ActualConnectedFieldFibreProperCover
import Mathlib.RingTheory.Localization.Away.Basic

/-! A connected-field-fibre condition on two successive actual principal
opens descends to an actual generic open of the original finite domain base. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open scoped nonZeroDivisors

namespace WP.AlgebraicGeometry.MarkedCurves

private abbrev scalar (A B : Type) [CommRing A] [CommRing B] [Algebra A B] :=
  Spec.map (CommRingCat.ofHom (algebraMap A B))

private theorem localizationAway_generic_point {R : Type} [CommRing R] [IsDomain R]
    (s : R) (hs : s ≠ 0) :
    letI : IsDomain (Localization.Away s) := IsLocalization.Away.isDomain _ hs
    (scalar R (Localization.Away s)) (⊥ : PrimeSpectrum (Localization.Away s)) =
      (⊥ : PrimeSpectrum R) := by
  let : IsDomain (Localization.Away s) := IsLocalization.Away.isDomain _ hs
  apply PrimeSpectrum.ext
  change Ideal.comap (algebraMap R (Localization.Away s)) ⊥ = ⊥
  exact Ideal.comap_bot_of_injective _
    (IsLocalization.injective (Localization.Away s)
      (powers_le_nonZeroDivisors_of_noZeroDivisors hs))

set_option maxHeartbeats 850000 in
-- The finite integral cover has a single point above the original generic point.
/-- Connectedness on an actual nested principal open of a finite domain
cover gives a generic open with connected original field fibres. -/
theorem exists_actualConnectedFieldFibres_over_nestedFiniteDomainOpen
    {A B : Type} [CommRing A] [IsDomain A] [CommRing B] [IsDomain B]
    [Algebra A B] [Module.Finite A B] (hAB : Function.Injective (algebraMap A B))
    {X : Scheme.{0}} (p : X ⟶ Spec (CommRingCat.of A))
    (d : B) (hd : d ≠ 0) (a : Localization.Away d) (ha : a ≠ 0)
    (h : ∀ (L : Type) [Field L]
      (z : Spec (CommRingCat.of L) ⟶ Spec (CommRingCat.of (Localization.Away a))),
      ConnectedSpace ↥(pullback p
        (z ≫ scalar (Localization.Away d) (Localization.Away a) ≫
          scalar B (Localization.Away d) ≫ scalar A B))) :
    ∃ W : (Spec (CommRingCat.of A)).Opens, (⊥ : PrimeSpectrum A) ∈ W ∧
      ∀ (K : Type) [Field K] (y : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of A)),
        y (IsLocalRing.closedPoint K) ∈ W → ConnectedSpace ↥(pullback p y) := by
  let T := Localization.Away d
  let V := Localization.Away a
  let q := scalar A B
  let s := scalar B T
  let t := scalar T V
  let j := t ≫ s
  let : IsDomain T := IsLocalization.Away.isDomain _ hd
  let : IsDomain V := IsLocalization.Away.isDomain _ ha
  let : IsFinite q := actualFiniteDomainAlgebra_SpecMap_isFinite A B
  let : Surjective q := actualFiniteDomainAlgebra_SpecMap_surjective A B hAB
  let : IsOpenImmersion s :=
    Scheme.isOpenImmersion_SpecMap_localizationAway (R := CommRingCat.of B) d
  let : IsOpenImmersion t :=
    Scheme.isOpenImmersion_SpecMap_localizationAway (R := CommRingCat.of T) a
  let : IsOpenImmersion j := inferInstanceAs (IsOpenImmersion (t ≫ s))
  let W := actualProperCoverInsideOpen q j
  have hW : (⊥ : PrimeSpectrum A) ∈ W := by
    rintro ⟨x, hx, hQ⟩
    have hUnder : x.asIdeal.under A = ⊥ := congrArg PrimeSpectrum.asIdeal hQ
    have hx0 : x.asIdeal = ⊥ := Ideal.eq_bot_of_under_eq_bot hUnder
    apply hx
    refine ⟨(⊥ : PrimeSpectrum V), ?_⟩
    have hbot : j (⊥ : PrimeSpectrum V) = (⊥ : PrimeSpectrum B) := by
      change s (t (⊥ : PrimeSpectrum V)) = _
      rw [localizationAway_generic_point a ha, localizationAway_generic_point d hd]
    exact hbot.trans (PrimeSpectrum.ext hx0).symm
  refine ⟨W, hW, actualConnectedFieldFibre_on_properCoverInsideOpen p q j ?_⟩
  intro L _ z
  have hz : z ≫ j ≫ q = z ≫ t ≫ s ≫ q := by
    change z ≫ ((t ≫ s) ≫ q) = _
    rw [Category.assoc]
  rw [hz]
  exact h L z

end WP.AlgebraicGeometry.MarkedCurves
