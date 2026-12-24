import Papers.WP.Proof.Geometry.Node.NodeBranchFiniteAlgebra
import Mathlib.RingTheory.Spectrum.Prime.RingHom

/-! Two actual prime ideals of the branch product lie above the node origin,
and they exhaust the prime-spectrum fibre. -/
noncomputable section
namespace WP.Geometry.NodeBranchFinite
open Polynomial NodeAlgebra

variable (K : Type*) [CommRing K] [IsDomain K]

def leftOriginHom : BranchProduct K →ₐ[K] K :=
  (atOrigin K).comp (AlgHom.fst K K[X] K[X])

def rightOriginHom : BranchProduct K →ₐ[K] K :=
  (atOrigin K).comp (AlgHom.snd K K[X] K[X])

@[simp] theorem leftOrigin_inclusion (a : CoordinateRing K) :
    leftOriginHom K (branchInclusion K a) = nodeResidue K a := rfl

@[simp] theorem rightOrigin_inclusion (a : CoordinateRing K) :
    rightOriginHom K (branchInclusion K a) = nodeResidue K a :=
  (nodeResidue_eq_right K a).symm

@[simp] theorem diagonal_residue (p : K[X]) :
    nodeResidue K (diagonalElement K p) = p.coeff 0 := by
  rw [← leftOrigin_inclusion, branchInclusion_diagonal]
  rfl

def nodeOrigin : PrimeSpectrum (CoordinateRing K) :=
  ⟨RingHom.ker (nodeResidue K), RingHom.ker_isPrime _⟩

def leftOrigin : PrimeSpectrum (BranchProduct K) :=
  ⟨RingHom.ker (leftOriginHom K), RingHom.ker_isPrime _⟩

def rightOrigin : PrimeSpectrum (BranchProduct K) :=
  ⟨RingHom.ker (rightOriginHom K), RingHom.ker_isPrime _⟩

theorem leftOrigin_asIdeal : (leftOrigin K).asIdeal =
    Ideal.prod (RingHom.ker (atOrigin K)) ⊤ := by
  ext p
  simp [leftOrigin, leftOriginHom, RingHom.mem_ker]

theorem rightOrigin_asIdeal : (rightOrigin K).asIdeal =
    Ideal.prod ⊤ (RingHom.ker (atOrigin K)) := by
  ext p
  simp [rightOrigin, rightOriginHom, RingHom.mem_ker]

@[simp] theorem comap_leftOrigin :
    PrimeSpectrum.comap (branchInclusion K).toRingHom (leftOrigin K) = nodeOrigin K := by
  apply PrimeSpectrum.ext
  ext a
  simp [leftOrigin, nodeOrigin, Ideal.mem_comap, RingHom.mem_ker]

@[simp] theorem comap_rightOrigin :
    PrimeSpectrum.comap (branchInclusion K).toRingHom (rightOrigin K) = nodeOrigin K := by
  apply PrimeSpectrum.ext
  ext a
  simp [rightOrigin, nodeOrigin, Ideal.mem_comap, RingHom.mem_ker]

theorem leftOrigin_ne_rightOrigin : leftOrigin K ≠ rightOrigin K := by
  intro h
  have he := congrArg (fun z : PrimeSpectrum (BranchProduct K) => leftIdempotent K ∈ z.asIdeal) h
  simp [leftOrigin, rightOrigin, leftOriginHom, rightOriginHom,
    leftIdempotent, RingHom.mem_ker] at he

/-- The set-theoretic prime-spectrum fibre consists of precisely two points. -/
theorem origin_fibre (p : PrimeSpectrum (BranchProduct K)) :
    PrimeSpectrum.comap (branchInclusion K).toRingHom p = nodeOrigin K ↔
      p = leftOrigin K ∨ p = rightOrigin K := by
  constructor
  · intro h
    rcases (Ideal.ideal_prod_prime p.asIdeal).mp p.isPrime with
      ⟨J, _, hJ⟩ | ⟨J, _, hJ⟩
    · left
      have hker : J = RingHom.ker (atOrigin K) := by
        ext q
        have hh := congrArg
          (fun z : PrimeSpectrum (CoordinateRing K) => diagonalElement K q ∈ z.asIdeal) h
        simpa [PrimeSpectrum.comap_asIdeal, Ideal.mem_comap, hJ,
          nodeOrigin, RingHom.mem_ker] using hh
      apply PrimeSpectrum.ext
      rw [hJ, hker, leftOrigin_asIdeal]
    · right
      have hker : J = RingHom.ker (atOrigin K) := by
        ext q
        have hh := congrArg
          (fun z : PrimeSpectrum (CoordinateRing K) => diagonalElement K q ∈ z.asIdeal) h
        simpa [PrimeSpectrum.comap_asIdeal, Ideal.mem_comap, hJ,
          nodeOrigin, RingHom.mem_ker] using hh
      apply PrimeSpectrum.ext
      rw [hJ, hker, rightOrigin_asIdeal]
  · rintro (rfl | rfl)
    · exact comap_leftOrigin K
    · exact comap_rightOrigin K

end WP.Geometry.NodeBranchFinite
