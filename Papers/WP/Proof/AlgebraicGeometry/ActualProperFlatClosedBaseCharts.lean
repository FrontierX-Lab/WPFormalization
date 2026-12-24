import Papers.WP.Proof.AlgebraicGeometry.ActualFlatPointwiseChartDescent
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen

/-! Detecting flatness of an actual proper family by flat source charts over closed base points. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1250000

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

namespace WP.AlgebraicGeometry

/-- For an actual closed morphism to an affine scheme, flat source charts
through points over the maximal ideals already test its flatness everywhere. -/
theorem actualFlat_ofFlatChartsAtClosedAffineBase
    {X : Scheme.{0}} {R : CommRingCat.{0}} (f : X ⟶ Spec R) [UniversallyClosed f]
    (h : ∀ (x : X), (f x).asIdeal.IsMaximal →
      ∃ (Z : Scheme.{0}) (j : Z ⟶ X) (z : Z), j z = x ∧ Flat j ∧ Flat (j ≫ f)) : Flat f := by
  apply actualFlat_of_pointwiseFlatCharts
  intro x
  obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal (f x).asIdeal (f x).isPrime.ne_top
  let t : Spec R := ⟨M, hM.isPrime⟩
  have hs : f x ⤳ t := (PrimeSpectrum.le_iff_specializes (f x) t).mp hle
  have hClosed : SpecializingMap f := f.isClosedMap.specializingMap
  have ht : t ∈ f '' closure ({x} : Set X) :=
    hClosed.closure_singleton_subset x (specializes_iff_mem_closure.mp hs)
  obtain ⟨x', hx', hfx'⟩ := ht
  have hMax : (f x').asIdeal.IsMaximal := hfx'.symm ▸ hM
  obtain ⟨Z, j, z, hjz, hj, hjf⟩ := h x' hMax
  let : Flat j := hj
  have hSpec : x ⤳ j z := hjz.symm ▸ specializes_iff_mem_closure.mpr hx'
  obtain ⟨z', _, hz'⟩ := (Flat.generalizingMap j) hSpec
  exact ⟨Z, j, z', hz', hj, hjf⟩

/-- The same pointwise test on affine base restrictions gives flatness of the
actual proper family over its original base. -/
theorem actualProperFlat_ofFlatChartsAtClosedBaseRestrictions
    {X Y : Scheme.{0}} (f : X ⟶ Y) [IsProper f]
    (h : ∀ {R : CommRingCat.{0}} (v : Spec R ⟶ Y) [IsOpenImmersion v]
      (x : ↥(pullback f v)), ((pullback.snd f v) x).asIdeal.IsMaximal →
        ∃ (Z : Scheme.{0}) (j : Z ⟶ pullback f v) (z : Z),
          j z = x ∧ Flat j ∧ Flat (j ≫ pullback.snd f v)) : Flat f := by
  refine (IsZariskiLocalAtTarget.iff_of_openCover (P := @Flat) Y.affineCover).mpr ?_
  intro i
  exact actualFlat_ofFlatChartsAtClosedAffineBase (pullback.snd f (Y.affineCover.f i))
    (h (Y.affineCover.f i))

end WP.AlgebraicGeometry
