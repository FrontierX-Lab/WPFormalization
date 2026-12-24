import Papers.WP.Proof.AlgebraicGeometry.ActualPencilMarkedExtension
import Papers.WP.Proof.AlgebraicGeometry.ActualPencilUniversalSocle
import Papers.WP.Proof.AlgebraicGeometry.ActualPencilSliceExtension
import Papers.WP.Proof.AlgebraicGeometry.ActualPencilSliceAtlas

/-! An étale atlas for the actual stable marked groupoid at every stable index. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves.PencilGrad

open PrestableLog PencilLift StableMarkedFamilyOver

variable {g n : ℕ} (hr : 2 < 2 * g + n) (m : ℕ)

open FourChart.LocalNode

local notation "U" => Spec (CommRingCat.of ℂ)

set_option maxHeartbeats 1100000 in
-- Retain the original morphism of marked curves across the prescribed extension.
theorem extension : PencilSlice.ExistsExtension (models hr m).ground (models hr m).family := by
  intro A _ _ _ σ _ _ x hx hx' hk G B hB
  let _ : Algebra ℂ A := σ.toAlgebra
  let _ : IsProper G.prestable.projection := G.prestable.proper
  let _ : Flat G.prestable.projection := G.prestable.flat
  have hleft : B.left = cut x := hB
  have H : IsPullback B.toLeft B.projection G.prestable.projection (cut x) :=
    hleft ▸ B.leftCart
  have H' := B.rightCart.paste_horiz (table_square hr m)
  have hu : (B.right ≫ baseTable hr m) ≫ Spec.algebraMap ℂ (param m g) =
      cut x ≫ Spec.algebraMap ℂ A := by
    rw [Category.assoc, ← table_ground, ← B.comm, hleft]
    rfl
  obtain ⟨t, v, ht, ht', hv, hc⟩ :=
    lift_universal_socle hx (hk x hx') hk H hu H'
  let I := Ideal.span ({x} : Set A)
  let _ : Nontrivial (A ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr
    ((Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hx')).trans_lt
      (IsLocalRing.maximalIdeal.isMaximal A).lt_top).ne
  let _ : IsLocalRing (A ⧸ I) :=
    IsLocalRing.of_surjective' (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective
  let _ : Subsingleton (Spec (CommRingCat.of A)) :=
    Ring.KrullDimLE.subsingleton_primeSpectrum A
  have hs : Surjective B.left :=
    ⟨fun y => ⟨IsLocalRing.closedPoint (A ⧸ I), Subsingleton.elim _ y⟩⟩
  exact marked_lift hr m B hs ht ((congrArg (· ≫ t) hleft).trans ht') hv hc

end WP.AlgebraicGeometry.MarkedCurves.PencilGrad

namespace WP.AlgebraicGeometry.MarkedCurves

open StableMarkedFamilyOver
local notation "U" => Spec (CommRingCat.of ℂ)

/-- Simultaneous étale coverage against every complex scheme, without
a Noetherian or finite type restriction on the test. -/
theorem exists_stable_marked_etale_atlas {g n : ℕ} (hr : 2 < 2 * g + n) :
    ∃ (J : Type) (Y : J → StableMarkedFamilyOver U g n),
      (∀ j, LocallyOfFinitePresentation (Y j).ground) ∧
        ∀ {T : Scheme.{0}} (q : T ⟶ U) (D : StableMarkedCurveFamily T g n), AtlasAt Y q D := by
  apply PencilSlice.atlas (PencilGrad.models hr) hr (PencilGrad.models_cover hr)
  intro i T r _ D P C hc
  exact PencilSlice.ExistsExtension.condition (PencilGrad.extension hr i) hr C hc

end WP.AlgebraicGeometry.MarkedCurves
