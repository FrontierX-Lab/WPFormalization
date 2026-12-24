import Papers.WP.Proof.AlgebraicGeometry.RelativeNodeIdealOnPrincipalOpen
import Mathlib.Tactic.Ring

/-! The actual local principal equation and its split fibre descend to one original affine principal open. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 400000

namespace WP.AlgebraicGeometry

/-- A genuine local principal equation with literal split fibre extends to an actual principal open and keeps its exact fibre equation. -/
theorem relativeNodeLiftedEquation_onPrincipalOpen
    {A : Type*} [CommRing A]
    (I M q : Ideal A) [q.IsPrime] (hI : I.FG) (u v : A)
    (g : Localization.AtPrime q)
    (hg : I.map (algebraMap A (Localization.AtPrime q)) = Ideal.span {g})
    (hFibre : g - (algebraMap A (Localization.AtPrime q)) (u * v) ∈
      M.map (algebraMap A (Localization.AtPrime q))) :
    ∃ d ∉ q, let T := Localization.Away d
      ∃ G : T, I.map (algebraMap A T) = Ideal.span {G} ∧
        G - (algebraMap A T) (u * v) ∈ M.map (algebraMap A T) := by
  let L := Localization.AtPrime q
  let loc := algebraMap A L
  have hGI : g ∈ I.map loc := hg.symm ▸ Ideal.subset_span (Set.mem_singleton g)
  obtain ⟨⟨n, s⟩, hns⟩ := (IsLocalization.mem_map_algebraMap_iff q.primeCompl L).mp hGI
  let J : Ideal A := Ideal.span {(n : A)}
  have hJI : J ≤ I := (Ideal.span_singleton_le_iff_mem I).mpr n.property
  have hJloc : J.map loc = Ideal.span {g} := by
    change (Ideal.span ({(n : A)} : Set A)).map loc = _
    rw [Ideal.map_span, Set.image_singleton, ← hns]
    exact Ideal.span_singleton_mul_right_unit (IsLocalization.map_units L s) g
  obtain ⟨t, ht, hIt⟩ := relativeNodeIdealEq_onPrincipalOpen I J q hI hJI (hg.trans hJloc.symm)
  have hNum : loc (n - (s : A) * (u * v)) ∈ M.map loc := by
    have hEq : loc (n - (s : A) * (u * v)) = loc s * (g - loc (u * v)) := by
      rw [map_sub, map_mul, ← hns]
      ring
    rw [hEq]
    exact Ideal.mul_mem_left _ _ hFibre
  obtain ⟨c, hc, hNumc⟩ := (IsLocalization.algebraMap_mem_map_algebraMap_iff q.primeCompl L M _).mp hNum
  let d : A := (s : A) * t * c
  have hd : d ∉ q := (inferInstance : q.IsPrime).mul_notMem
    ((inferInstance : q.IsPrime).mul_notMem s.property ht) hc
  let T := Localization.Away d
  let aa := algebraMap A T
  have hdUnit : IsUnit (aa d) := IsLocalization.Away.algebraMap_isUnit (S := T) d
  have hFactor (x : A) (hx : x ∣ d) : IsUnit (aa x) :=
    isUnit_of_dvd_unit (map_dvd aa hx) hdUnit
  have hsUnit : IsUnit (aa s) := hFactor s ⟨t * c, by unfold d; rw [mul_assoc]⟩
  have htUnit : IsUnit (aa t) := hFactor t ⟨(s : A) * c, by unfold d; ac_rfl⟩
  have hcUnit : IsUnit (aa c) := hFactor c ⟨(s : A) * t, by unfold d; ac_rfl⟩
  let lift : Localization.Away t →+* T := IsLocalization.Away.lift t htUnit
  have hLift : lift.comp (algebraMap A (Localization.Away t)) = aa := by
    apply RingHom.ext
    intro x
    exact IsLocalization.Away.lift_eq (S := Localization.Away t) (g := aa) t htUnit x
  have hIJ : I.map aa = J.map aa := by
    rw [← hLift, ← Ideal.map_map, ← Ideal.map_map, hIt]
  let st := hsUnit.unit
  let G : T := (↑st⁻¹ : T) * aa n
  have hGs : aa s * G = aa n := by
    change aa s * ((↑st⁻¹ : T) * aa n) = _
    rw [← hsUnit.unit_spec, ← mul_assoc, Units.mul_inv, one_mul]
  refine ⟨d, hd, G, ?_, ?_⟩
  · change I.map aa = Ideal.span {G}
    rw [hIJ, show J.map aa = Ideal.span {aa n} by
      change (Ideal.span ({(n : A)} : Set A)).map aa = _
      rw [Ideal.map_span, Set.image_singleton], ← hGs,
      Ideal.span_singleton_mul_left_unit hsUnit]
  · change G - aa (u * v) ∈ M.map aa
    apply (Ideal.unit_mul_mem_iff_mem _ hsUnit).mp
    rw [mul_sub, hGs, ← map_mul, ← map_sub]
    apply (Ideal.unit_mul_mem_iff_mem _ hcUnit).mp
    rw [← map_mul]
    exact Ideal.mem_map_of_mem _ hNumc

end WP.AlgebraicGeometry
