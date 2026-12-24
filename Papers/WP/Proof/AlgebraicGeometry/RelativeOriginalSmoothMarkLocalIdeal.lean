import Papers.WP.Proof.AlgebraicGeometry.RelativeClosedMarkFibreAugmentation
import Papers.WP.Proof.AlgebraicGeometry.RelativeFibreQuotientAtPrime
import Papers.WP.Proof.AlgebraicGeometry.RelativeFlatMarkRegularPrincipal
import Papers.WP.Proof.AlgebraicGeometry.FieldMarkRegularAtPrime

/-! Lifting the actual smooth field marking ideal to the original local affine curve. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000

namespace WP.AlgebraicGeometry

variable {R A : Type} [CommRing R] [CommRing A] [Algebra R A] [IsNoetherianRing A]
  [Module.Flat R A] (ε : A →ₐ[R] R) (m : Ideal R) [m.IsMaximal]

private abbrev P := relativeClosedMarkPrime ε m
private abbrev I := RingHom.ker ε.toRingHom
private abbrev J := m.map (algebraMap R A)
private abbrev K := R ⧸ m
private abbrev F := A ⧸ J (A := A) m
private abbrev Aₚ := Localization.AtPrime (P ε m)
private abbrev Rₘ := Localization.AtPrime m
private abbrev Jₚ := (J (A := A) m).map (algebraMap A (Aₚ ε m))
private abbrev Fₚ := Aₚ ε m ⧸ Jₚ ε m

omit [IsNoetherianRing A] [Module.Flat R A] [m.IsMaximal] in
private theorem fibreIdeal_le_markingPrime : J (A := A) m ≤ P ε m := by
  rw [Ideal.map_le_iff_le_comap]
  intro x hx
  change ε (algebraMap R A x) ∈ m
  rwa [ε.commutes]

/-- A regular principal mark in the actual local closed fibre lifts to a
regular principal ideal of the original marking in the actual local curve. -/
theorem relativeOriginalSmoothMark_localRegularPrincipal
    (hFibre : letI : Field (K m) := Ideal.Quotient.field m
      fieldMarkRegularAtPrime (relativeClosedMarkFibreAugmentation ε m)) :
    ∃ g : Aₚ ε m, (I ε).map (algebraMap A (Aₚ ε m)) = Ideal.span {g} ∧
      g ∈ nonZeroDivisorsRight (Aₚ ε m) := by
  let : Field (K m) := Ideal.Quotient.field m
  let : Algebra (Rₘ m) (Aₚ ε m) := relativeClosedMarkLocalAlgebra ε m
  let : Module.Flat (Rₘ m) (Aₚ ε m) := relativeClosedMarkLocalAlgebra_flat ε m
  let en := relativeClosedMarkLocalAugmentation ε m
  let Iₗ := RingHom.ker en.toRingHom
  let q := relativeClosedMarkFibreAugmentation ε m
  let Q := RingHom.ker q.toRingHom
  let : Q.IsPrime := RingHom.ker_isPrime q.toRingHom
  let L := Localization.AtPrime Q
  let π := Ideal.Quotient.mk (J (A := A) m)
  let πₚ := Ideal.Quotient.mk (Jₚ ε m)
  have hJP : J (A := A) m ≤ P ε m := fibreIdeal_le_markingPrime ε m
  have hQ : relativeFibreQuotientPrime (P ε m) (J (A := A) m) = Q := by
    change (P ε m).map π = Q
    have h := relativeClosedMarkFibreAugmentation_ker_comap ε m
    change Q.comap π = P ε m at h
    rw [← h, Ideal.map_comap_of_surjective π Ideal.Quotient.mk_surjective]
  have hQ₀ : (relativeFibreQuotientPrime (P ε m) (J (A := A) m)).IsPrime := by
    rw [hQ]
    infer_instance
  have hMon : (relativeFibreQuotientPrime (P ε m) (J (A := A) m)).primeCompl = Q.primeCompl := by
    ext x
    change x ∉ relativeFibreQuotientPrime (P ε m) (J (A := A) m) ↔ x ∉ Q
    rw [hQ]
  let : IsLocalization Q.primeCompl (Fₚ ε m) := by
    rw [← hMon]
    exact relativeFibreQuotient_isLocalization (P ε m) (J (A := A) m) hJP
  let e := IsLocalization.algEquiv Q.primeCompl L (Fₚ ε m)
  have hI : Iₗ = (I ε).map (algebraMap A (Aₚ ε m)) := relativeClosedMarkLocalAugmentation_ker ε m
  have hF : Q = (I ε).map π := relativeClosedMarkFibreAugmentation_ker ε m
  have hp : (algebraMap (F (A := A) m) (Fₚ ε m)).comp π = πₚ.comp (algebraMap A (Aₚ ε m)) := rfl
  have hMark : Iₗ.map πₚ = (Q.map (algebraMap (F (A := A) m) L)).map e.toRingHom := by
    have hComm : e.toRingHom.comp (algebraMap (F (A := A) m) L) = algebraMap (F (A := A) m) (Fₚ ε m) :=
      RingHom.ext e.commutes
    rw [hI, Ideal.map_map, Ideal.map_map, hComm, hF, Ideal.map_map, hp]
  obtain ⟨z, hz, hzReg⟩ := hFibre
  have hS : Iₗ.map πₚ = Ideal.span {e z} := by
    rw [hMark, hz, Ideal.map_span, Set.image_singleton]
    rfl
  have hzMem : e z ∈ Iₗ.map πₚ := hS.symm ▸ Ideal.subset_span (Set.mem_singleton (e z))
  obtain ⟨g, hg, hg₀⟩ := (Ideal.mem_map_iff_of_surjective πₚ Ideal.Quotient.mk_surjective).mp hzMem
  have hRegular : e z ∈ nonZeroDivisorsRight (Fₚ ε m) := by
    rw [mem_nonZeroDivisorsRight_iff] at hzReg ⊢
    intro x hx
    obtain ⟨x₀, rfl⟩ := e.surjective x
    rw [← map_mul, ← map_zero e] at hx
    rw [hzReg x₀ (e.injective hx), map_zero]
  let n := IsLocalRing.maximalIdeal (Rₘ m)
  have hn : n.map (algebraMap (Rₘ m) (Aₚ ε m)) = Jₚ ε m := by
    have hBase : m.map (algebraMap R (Rₘ m)) = n := IsLocalization.AtPrime.map_eq_maximalIdeal m (Rₘ m)
    rw [← hBase, Ideal.map_map]
    change m.map ((algebraMap (Rₘ m) (Aₚ ε m)).comp (algebraMap R (Rₘ m))) =
      (m.map (algebraMap R A)).map (algebraMap A (Aₚ ε m))
    rw [Ideal.map_map]
    congr 1
    apply RingHom.ext
    intro r
    have hUnder : m = (P ε m).comap (algebraMap R A) := by
      ext x
      change x ∈ m ↔ ε (algebraMap R A x) ∈ m
      rw [ε.commutes]
      rfl
    exact Localization.localRingHom_to_map m (P ε m) (algebraMap R A) hUnder r
  have hN : n.map (algebraMap (Rₘ m) (Aₚ ε m)) ≤ IsLocalRing.maximalIdeal (Aₚ ε m) := by
    rw [hn, ← IsLocalization.AtPrime.map_eq_maximalIdeal (P ε m) (Aₚ ε m)]
    exact Ideal.map_mono hJP
  have hData : Iₗ.map (Ideal.Quotient.mk (n.map (algebraMap (Rₘ m) (Aₚ ε m)))) =
      Ideal.span {Ideal.Quotient.mk (n.map (algebraMap (Rₘ m) (Aₚ ε m))) g} ∧
      Ideal.Quotient.mk (n.map (algebraMap (Rₘ m) (Aₚ ε m))) g ∈
        nonZeroDivisorsRight (Aₚ ε m ⧸ n.map (algebraMap (Rₘ m) (Aₚ ε m))) := by
    rw [hn]
    change Iₗ.map πₚ = Ideal.span {πₚ g} ∧ πₚ g ∈ nonZeroDivisorsRight (Fₚ ε m)
    rw [hg₀]
    exact ⟨hS, hRegular⟩
  obtain ⟨hG, hG'⟩ := relativeFlatMark_regularPrincipalOfFibre en n hN g hg hData.1 hData.2
  exact ⟨g, hI.symm.trans hG, hG'⟩

end WP.AlgebraicGeometry
