import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneNormalPatch
import Mathlib.RingTheory.Localization.LocalizationLocalization

/-! The generic and complex points factor through a common local test. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

namespace WP.AlgebraicGeometry.MarkedCurves.Deligne.Retained

local notation:max "pt " R:max => Spec (CommRingCat.of R)
open IsLocalRing
namespace Normal
variable {R : Type} [CommRing R] [IsDomain R] [Algebra ℂ R]
local notation "η" => Spec.algebraMap R (FractionRing R)
structure LocalTest (w : pt ℂ ⟶ pt R) where
  O : Type
  [ring : CommRing O]
  [localRing : IsLocalRing O]
  [alg : Algebra ℂ O]
  j : pt O ⟶ pt R
  t : pt (FractionRing R) ⟶ pt O
  c : pt ℂ ⟶ pt O
  centre : j (closedPoint O) = w (closedPoint ℂ)
  special : c ≫ j = w
  generic : t ≫ j = η
  inj : Function.Injective (Spec.preimage t).hom

attribute [instance] LocalTest.ring LocalTest.localRing LocalTest.alg

set_option maxHeartbeats 850000 in
-- The localisation at the image prime shares the original fraction field.
theorem local_test (w : pt ℂ ⟶ pt R) : Nonempty (LocalTest w) := by
  let P : PrimeSpectrum R := w (closedPoint ℂ)
  let O := Localization.AtPrime P.asIdeal
  let j := Spec.algebraMap R O
  let t := Spec.algebraMap O (FractionRing R)
  let k := (Spec.preimage w).hom
  have hk (x : P.asIdeal.primeCompl) : IsUnit (k x) := by
    apply notMem_maximalIdeal.mp
    let y : R := x.val
    have hx : y ∉ P.asIdeal := x.property
    unfold P at hx
    rw [← Spec.map_preimage w] at hx
    exact hx
  let c := Spec.map (CommRingCat.ofHom (IsLocalization.lift (S := O) hk))
  let _ : Algebra ℂ O := ((algebraMap R O).comp (algebraMap ℂ R)).toAlgebra
  refine ⟨⟨O,j,t,c,?_,?_,?_,?_⟩⟩
  · exact PrimeSpectrum.ext (IsLocalization.AtPrime.under_maximalIdeal O P.asIdeal)
  · unfold c j Spec.algebraMap
    rw [← Spec.map_comp]
    refine Eq.trans ?_ (Spec.map_preimage w)
    exact congrArg Spec.map (CommRingCat.hom_ext (IsLocalization.lift_comp hk))
  · unfold j t Spec.algebraMap
    rw [← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext (IsScalarTower.algebraMap_eq R O _).symm)
  unfold t Spec.algebraMap
  rw [Spec.preimage_map]
  exact IsFractionRing.injective O (FractionRing R)

end Normal

end WP.AlgebraicGeometry.MarkedCurves.Deligne.Retained
