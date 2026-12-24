import Papers.WP.Proof.AlgebraicGeometry.ActualProperFlatClosedBaseCharts
import Mathlib.AlgebraicGeometry.PullbackCarrier

/-! Flat actual source charts spread from points over closed affine base points. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

namespace WP.AlgebraicGeometry

/-- For the original proper morphism, actual flat source charts with a property
of the chart maps themselves extend from closed points of affine base opens to
all original points. -/
theorem actualPointwiseFlatSourceChartMaps_of_closedAffineBase
    {X Y : Scheme.{0}} (f : X ⟶ Y) [IsProper f]
    (P : ∀ {Q : Scheme.{0}}, (Q ⟶ X) → Prop)
    (h : ∀ {R : CommRingCat.{0}} (v : Spec R ⟶ Y) [IsOpenImmersion v]
      (z : ↥(pullback f v)), ((pullback.snd f v) z).asIdeal.IsMaximal →
        ∃ (Q : Scheme.{0}) (j : Q ⟶ X) (q : Q),
          j q = pullback.fst f v z ∧ Flat j ∧ P j) :
    ∀ x : X, ∃ (Q : Scheme.{0}) (j : Q ⟶ X) (q : Q), j q = x ∧ Flat j ∧ P j := by
  intro x
  obtain ⟨U, hU, hx, _⟩ := exists_isAffineOpen_mem_and_subset (U := (⊤ : Y.Opens)) (show f x ∈ (⊤ : Y.Opens) from trivial)
  let v := hU.fromSpec
  let t := hU.isoSpec.hom ⟨f x, hx⟩
  have ht : v t = f x := by
    change hU.fromSpec (hU.isoSpec.hom ⟨f x, hx⟩) = _
    rw [← Scheme.Hom.comp_apply, hU.isoSpec_hom_fromSpec]
    rfl
  obtain ⟨z, hz, _⟩ := Scheme.Pullback.exists_preimage_pullback (f := f) (g := v) x t ht.symm
  let p := pullback.snd f v
  obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal (p z).asIdeal (p z).isPrime.ne_top
  let m : Spec Γ(Y, U) := ⟨M, hM.isPrime⟩
  have hs : p z ⤳ m := (PrimeSpectrum.le_iff_specializes (p z) m).mp hle
  have hClosed : SpecializingMap p := p.isClosedMap.specializingMap
  have hm : m ∈ p '' closure ({z} : Set ↥(pullback f v)) :=
    hClosed.closure_singleton_subset z (specializes_iff_mem_closure.mp hs)
  obtain ⟨z', hz', hpz⟩ := hm
  have hMax : (p z').asIdeal.IsMaximal := hpz.symm ▸ hM
  obtain ⟨Q, j, q, hq, hj, hP⟩ := h v z' hMax
  let : Flat j := hj
  have hSpec : x ⤳ j q := by
    rw [hq, ← hz]
    exact (specializes_iff_mem_closure.mpr hz').map (pullback.fst f v).continuous
  obtain ⟨q', _, hq'⟩ := (Flat.generalizingMap j) hSpec
  exact ⟨Q, j, q', hq', hj, hP⟩


/-- For the original proper morphism, actual flat source charts with a property
of their original composites extend from closed points of affine base opens to
all original points. -/
theorem actualPointwiseFlatSourceCharts_of_closedAffineBase
    {X Y : Scheme.{0}} (f : X ⟶ Y) [IsProper f]
    (P : ∀ {Q : Scheme.{0}}, (Q ⟶ Y) → Prop)
    (h : ∀ {R : CommRingCat.{0}} (v : Spec R ⟶ Y) [IsOpenImmersion v]
      (z : ↥(pullback f v)), ((pullback.snd f v) z).asIdeal.IsMaximal →
        ∃ (Q : Scheme.{0}) (j : Q ⟶ X) (q : Q),
          j q = pullback.fst f v z ∧ Flat j ∧ P (j ≫ f)) :
    ∀ x : X, ∃ (Q : Scheme.{0}) (j : Q ⟶ X) (q : Q), j q = x ∧ Flat j ∧ P (j ≫ f) :=
  actualPointwiseFlatSourceChartMaps_of_closedAffineBase f (fun {_} j => P (j ≫ f)) h

end WP.AlgebraicGeometry
