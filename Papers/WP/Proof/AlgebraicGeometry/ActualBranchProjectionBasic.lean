import Papers.WP.Proof.AlgebraicGeometry.ActualBranchProjectionOrigin

/-! Shrink by a polynomial on the line while retaining the entire finite preimage. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Prestable WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry.MarkedCurves.IntegralCover


open WP.AlgebraicGeometry.UniversalSmoothing WP.Geometry.NodeAlgebra
open NodeLaurent Polynomial IsLocalRing
open SepTree SepTree.AxisChart
open scoped WP.AlgebraicGeometry.UniversalSmoothing.BaseChange

variable {R A : Type} [CommRing R] [CommRing A]

theorem whole_basic (f : R →+* A) (hf : f.IsIntegral)
    (P : PrimeSpectrum A) (hu : ∀ q, PrimeSpectrum.comap f q = PrimeSpectrum.comap f P → q = P)
    (U : TopologicalSpace.Opens (PrimeSpectrum A)) (hx : P ∈ U) :
    ∃ s : R, f s ∉ P.asIdeal ∧ PrimeSpectrum.basicOpen (f s) ≤ U := by
  let F := PrimeSpectrum.comap f
  have hc := PrimeSpectrum.isClosedMap_comap_of_isIntegral f hf _ U.isOpen.isClosed_compl
  have h : F P ∈ (F '' (U : Set (PrimeSpectrum A))ᶜ)ᶜ := by
    rintro ⟨q, hq, he⟩
    exact hq ((hu q he).symm ▸ hx)
  obtain ⟨_, ⟨_, ⟨s, rfl⟩, rfl⟩, hs, ht⟩ :=
    PrimeSpectrum.isBasis_basic_opens.exists_subset_of_mem_open h hc.isOpen_compl
  refine ⟨s, hs, ?_⟩
  intro q hq
  by_contra he
  exact (show F q ∈ (F '' (U : Set (PrimeSpectrum A))ᶜ)ᶜ from ht hq) ⟨q, he, rfl⟩

variable [IsLocalRing R] [Algebra R A]

theorem origin_unit (f : R[X] →ₐ[R] A) (P : PrimeSpectrum A)
    (hP : PrimeSpectrum.comap (algebraMap R A) P = closedPoint R)
    (hx : f X ∈ P.asIdeal) (s : R[X]) (hs : f s ∉ P.asIdeal) : IsUnit (s.eval 0) := by
  apply notMem_maximalIdeal.mp
  intro hc
  have hm : f (C (s.eval 0)) ∈ P.asIdeal := by
    rw [show f (C (s.eval 0)) = _ from f.commutes _]
    change s.eval 0 ∈ (PrimeSpectrum.comap (algebraMap R A) P).asIdeal
    rw [hP]
    exact hc
  have hd : X ∣ s - C (s.eval 0) := by simpa using
    (X_sub_C_dvd_sub_C_eval (p := s) (a := 0))
  obtain ⟨u, hu⟩ := hd
  apply hs
  rw [← P.asIdeal.sub_mem_iff_left hm, ← map_sub, hu, map_mul]
  exact P.asIdeal.mul_mem_right _ hx

end WP.AlgebraicGeometry.MarkedCurves.IntegralCover
