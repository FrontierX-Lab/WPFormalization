import Papers.WP.Proof.AlgebraicGeometry.ActualStableLogarithmicArbitrarySections
import Papers.WP.Proof.AlgebraicGeometry.ActualStableCechTripleScalarFamilies

/-! The three original geometric triple isomorphisms as logarithmic section maps. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.AlgebraicGeometry.AffineDescent.AffineCech
open scoped TensorProduct

namespace WP.AlgebraicGeometry.MarkedCurves.ArbitraryLogarithmic

@[elab_without_expected_type]
private theorem compositeThroughRingEquiv
    {A B C X Y Z : Type} [CommRing A] [CommRing B] [CommRing C]
    [CommRing X] [CommRing Y] [CommRing Z]
    (e₁ : A ≃+* X) (e₂ : B ≃+* Y) (e₃ : C ≃+* Z)
    (a : Y →+* X) (b : Z →+* Y) (c : Z →+* X) (h : a.comp b = c) :
    (e₁.symm.toRingHom.comp (a.comp e₂.toRingHom)).comp
        (e₂.symm.toRingHom.comp (b.comp e₃.toRingHom)) =
      e₁.symm.toRingHom.comp (c.comp e₃.toRingHom) := by
  ext z
  change e₁.symm (a (e₂ (e₂.symm (b (e₃ z))))) = e₁.symm (c (e₃ z))
  rw [RingEquiv.apply_symm_apply]
  exact congrArg e₁.symm (DFunLike.congr_fun h (e₃ z))

variable {R S : Type} [CommRing R] [CommRing S] [Algebra R S] [Module.Flat R S]
    {g n : ℕ} (F : StableMarkedCurveFamily (Spec (CommRingCat.of S)) g n)

local notation "u" => Spec.map (CommRingCat.ofHom (algebraMap R S))
local notation "T₁" => S ⊗[R] (S ⊗[R] S)
local notation "T₂" => MiddleTripleScalarRing R S
local notation "T₃" => LastTripleScalarRing R S
local notation "Sections" => ringOf F

variable (a : cartesianStableFamily F (pullback.fst (Spec.algebraMap R S) (Spec.algebraMap R S)) ≅
    cartesianStableFamily F (pullback.snd (Spec.algebraMap R S) (Spec.algebraMap R S)))

local notation "b₁" => changeRing (S := T₁) F
local notation "b₂" => changeRing (S := T₂) F
local notation "b₃" => changeRing (S := T₃) F

/-- The original first-to-middle marked pullback determines the first section map. -/
def tripleMap₁₂ : (T₁ ⊗[S] Sections) →+* (T₂ ⊗[S] Sections) :=
  (b₂).toRingEquiv.symm.toRingHom.comp
    ((forward (actualStableCechTripleScalarIso₁₂ F a)).comp (b₁).toRingEquiv.toRingHom)

/-- The original middle-to-last marked pullback determines the second section map. -/
def tripleMap₂₃ : (T₂ ⊗[S] Sections) →+* (T₃ ⊗[S] Sections) :=
  (b₃).toRingEquiv.symm.toRingHom.comp
    ((forward (actualStableCechTripleScalarIso₂₃ F a)).comp (b₂).toRingEquiv.toRingHom)

/-- The original first-to-last marked pullback determines the outer section map. -/
def tripleMap₁₃ : (T₁ ⊗[S] Sections) →+* (T₃ ⊗[S] Sections) :=
  (b₃).toRingEquiv.symm.toRingHom.comp
    ((forward (actualStableCechTripleScalarIso₁₃ F a)).comp (b₁).toRingEquiv.toRingHom)

set_option maxRecDepth 7000 in
set_option maxHeartbeats 1400000 in
-- Compare the actual three section equivalences only after the original cocycle is applied.
/-- The original geometric cocycle composes the three original section maps. -/
theorem tripleMap_comp (h : StableMarkedCechCocycle u F a) :
    (tripleMap₂₃ F a).comp (tripleMap₁₂ F a) = tripleMap₁₃ F a := by
  let x := actualStableCechTripleScalarIso₁₂ F a
  let y := actualStableCechTripleScalarIso₂₃ F a
  let z := actualStableCechTripleScalarIso₁₃ F a
  have hc : (forward y).comp (forward x) = forward z :=
    (forward_comp x y).trans (congrArg forward (actualStableCechTripleScalarIso_comp F a h))
  have action := compositeThroughRingEquiv (b₃).toRingEquiv (b₂).toRingEquiv (b₁).toRingEquiv
    (forward y) (forward x) (forward z)
  have result := action hc
  exact result

end WP.AlgebraicGeometry.MarkedCurves.ArbitraryLogarithmic
