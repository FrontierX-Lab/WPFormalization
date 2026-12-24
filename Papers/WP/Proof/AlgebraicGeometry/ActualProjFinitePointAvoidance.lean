import Mathlib.Algebra.Module.Submodule.Union
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic

/-! Over an infinite field a single homogeneous section of a globally
generated degree avoids any prescribed finite family of projective points. -/

noncomputable section
set_option autoImplicit false

open AlgebraicGeometry
open scoped BigOperators

namespace WP.AlgebraicGeometry

universe u v w

variable {K : Type u} [Field K] [Infinite K]
    {A : Type v} [CommRing A] [Algebra K A]
    (𝒜 : ℕ → Submodule K A) [GradedRing 𝒜]
    {I : Type w} [Finite I]

/-- A homogeneous element of the prescribed degree misses all the given
projective primes if at each prime one such element is available. -/
theorem exists_actualProj_homogeneous_avoidance (p : I → Proj 𝒜) (d : ℕ)
    (h : ∀ i, ∃ f : 𝒜 d, p i ∈ Proj.basicOpen 𝒜 (f : A)) :
    ∃ f : 𝒜 d, ∀ i, p i ∈ Proj.basicOpen 𝒜 (f : A) := by
  let V (i : I) : Submodule K (𝒜 d) :=
    (Submodule.restrictScalars K ((p i).asHomogeneousIdeal.toIdeal : Submodule A A)).comap
      (𝒜 d).subtype
  have hV (i : I) : V i ≠ ⊤ := by
    obtain ⟨f, hf⟩ := h i
    intro htop
    have hfV : f ∈ V i := by rw [htop]; exact Submodule.mem_top
    exact (Proj.mem_basicOpen 𝒜 (f : A) (p i)).mp hf hfV
  obtain ⟨f, hf⟩ := Submodule.exists_forall_notMem_of_forall_ne_top V hV
  exact ⟨f, fun i => (Proj.mem_basicOpen 𝒜 (f : A) (p i)).mpr (hf i)⟩

/-- The degree can be chosen positive by passing to a common multiple
of the degrees of the actual projective affine opens at the given points. -/
theorem exists_actualProj_positive_homogeneous_avoidance (p : I → Proj 𝒜) :
    ∃ (d : ℕ) (_ : 0 < d) (f : 𝒜 d), ∀ i, p i ∈ Proj.basicOpen 𝒜 (f : A) := by
  classical
  let : Fintype I := Fintype.ofFinite I
  let C := Proj.affineOpenCover 𝒜
  let m (i : I) : ℕ := (C.idx (p i)).1
  let g (i : I) : 𝒜 (m i) := (C.idx (p i)).2
  have hm (i : I) : 0 < m i := (C.idx (p i)).1.2
  have hg (i : I) : p i ∈ Proj.basicOpen 𝒜 (g i : A) := by
    have h := C.covers (p i)
    change p i ∈ (Proj.awayι 𝒜 (g i : A) (g i).2 (hm i)).opensRange at h
    rwa [Proj.opensRange_awayι] at h
  let d := ∏ i, m i
  have hd : 0 < d := Finset.prod_pos fun i _ => hm i
  suffices hex : ∃ f : 𝒜 d, ∀ i, p i ∈ Proj.basicOpen 𝒜 (f : A) by
    obtain ⟨f, hf⟩ := hex
    exact ⟨d, hd, f, hf⟩
  refine exists_actualProj_homogeneous_avoidance 𝒜 p d fun i => ?_
  obtain ⟨e, he⟩ := Finset.dvd_prod_of_mem m (Finset.mem_univ i)
  have hdMul : d = m i * e := he
  have hePos : 0 < e := by
    apply Nat.pos_of_ne_zero
    intro heZero
    rw [hdMul, heZero, Nat.mul_zero] at hd
    exact (Nat.lt_irrefl 0) hd
  have heGrade : (g i : A) ^ e ∈ 𝒜 d := by
    rw [hdMul, Nat.mul_comm (m i) e, ← Nat.nsmul_eq_mul]
    exact SetLike.pow_mem_graded e (g i).2
  exact ⟨⟨(g i : A) ^ e, heGrade⟩, by
    change p i ∈ Proj.basicOpen 𝒜 ((g i : A) ^ e)
    rw [Proj.basicOpen_pow 𝒜 _ e hePos]
    exact hg i⟩

end WP.AlgebraicGeometry
