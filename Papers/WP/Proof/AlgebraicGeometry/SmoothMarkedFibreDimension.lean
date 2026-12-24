import Mathlib.RingTheory.RingHom.StandardSmooth
import Mathlib.RingTheory.RingHom.Flat
import Mathlib.RingTheory.Ideal.GoingDown
import Mathlib.RingTheory.Spectrum.Prime.Noetherian
import Mathlib.RingTheory.Unramified.Field
import Mathlib.Topology.KrullDimension

/-! The dimension of a smooth affine chart along a rational mark. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves

private theorem rationalPolynomialPrimeChain {K : Type} [Field K] {n : ℕ}
    (r : MvPolynomial (Fin n) K →ₐ[K] K) (hn : 2 ≤ n) :
    ∃ p q : PrimeSpectrum (MvPolynomial (Fin n) K),
      p.asIdeal < q.asIdeal ∧ q.asIdeal < RingHom.ker r := by
  classical
  let i : Fin n := ⟨0, by omega⟩
  let j : Fin n := ⟨1, by omega⟩
  have hij : i ≠ j := fun h => (by decide : (0 : ℕ) ≠ 1) (congrArg Fin.val h)
  let a (k : Fin n) := r (MvPolynomial.X k)
  let f : MvPolynomial (Fin n) K →ₐ[K] Polynomial K :=
    MvPolynomial.aeval fun k => if k = j then Polynomial.X else Polynomial.C (a k)
  let p : Ideal (MvPolynomial (Fin n) K) := ⊥
  let q := RingHom.ker f
  have hp : p.IsPrime := inferInstance
  have hq : q.IsPrime := RingHom.ker_isPrime f
  have hr : (Polynomial.aeval (a j)).comp f = r := by
    apply MvPolynomial.algHom_ext
    intro k
    by_cases hk : k = j
    · subst k
      simp [f, a]
    · simp [f, a, hk]
  have hq_le : q ≤ RingHom.ker r := by
    intro x hx
    have hx' : f x = 0 := RingHom.mem_ker.mp hx
    rw [RingHom.mem_ker, ← hr, AlgHom.comp_apply, hx', map_zero]
  have hpq : p < q := by
    refine lt_of_le_of_ne bot_le ?_
    intro h
    have hmem : MvPolynomial.X i - MvPolynomial.C (a i) ∈ q := by
      rw [RingHom.mem_ker]
      simp [f, hij]
    have hz : MvPolynomial.X i - MvPolynomial.C (a i) = 0 := by
      apply Ideal.mem_bot.mp
      change MvPolynomial.X i - MvPolynomial.C (a i) ∈ p
      rw [h]
      exact hmem
    have hc := congrArg (MvPolynomial.aeval (R := K) (fun _ : Fin n => a i + 1))
      (sub_eq_zero.mp hz)
    simp at hc
  have hqr : q < RingHom.ker r := by
    refine lt_of_le_of_ne hq_le ?_
    intro h
    have hm : MvPolynomial.X j - MvPolynomial.C (a j) ∈ RingHom.ker r := by
      simp [a, RingHom.mem_ker]
    have hm' : MvPolynomial.X j - MvPolynomial.C (a j) ∈ q := h.symm ▸ hm
    rw [RingHom.mem_ker] at hm'
    have hz : (Polynomial.X : Polynomial K) - Polynomial.C (a j) = 0 := by
      simpa [f] using hm'
    have hc := congrArg (fun g : Polynomial K => g.coeff 1) (sub_eq_zero.mp hz)
    simp at hc
  exact ⟨⟨p, hp⟩, ⟨q, hq⟩, hpq, hqr⟩

/-- A standard smooth, augmented affine chart over a field in Krull dimension
at most one has relative dimension at most one. -/
theorem affineMarkedFibre_relativeDimension_le_one {K B : Type} [Field K] [CommRing B]
    [Algebra K B] {n : ℕ} [Algebra.IsStandardSmoothOfRelativeDimension n K B]
    (ε : B →ₐ[K] K) (hd : ringKrullDim B ≤ 1) : n ≤ 1 := by
  by_contra! hn
  let P := MvPolynomial (Fin n) K
  obtain ⟨g, hg⟩ := Algebra.IsStandardSmoothOfRelativeDimension.exists_etale_mvPolynomial n K B
  let : Algebra P B := g.toRingHom.toAlgebra
  have hflat : Module.Flat P B :=
    RingHom.flat_algebraMap_iff.mp (RingHom.Etale.iff_flat_and_formallyUnramified.mp hg).1
  let Q := RingHom.ker ε
  have hQ : Q.IsPrime := RingHom.ker_isPrime ε
  have hr : (RingHom.ker (ε.comp g)).IsPrime := RingHom.ker_isPrime (ε.comp g)
  have hcomap : Q.LiesOver (RingHom.ker (ε.comp g)) := ⟨rfl⟩
  obtain ⟨p, q, hpq, hqQ⟩ :=
    rationalPolynomialPrimeChain (ε.comp g) (by omega)
  obtain ⟨Q', hQ'Q, hQ', hQ'o⟩ :=
    Ideal.exists_ideal_lt_liesOver_of_lt (R := P) (S := B) Q hqQ
  obtain ⟨P', hP'Q', hP', _⟩ :=
    Ideal.exists_ideal_lt_liesOver_of_lt (R := P) (S := B) Q' hpq
  have hd' : Order.krullDim (PrimeSpectrum B) ≤ 1 := hd
  have hminmax := (Order.krullDim_le_one_iff.mp hd') ⟨Q', hQ'⟩
  have h₁ : (⟨P', hP'⟩ : PrimeSpectrum B) < ⟨Q', hQ'⟩ := hP'Q'
  have h₂ : (⟨Q', hQ'⟩ : PrimeSpectrum B) < ⟨Q, hQ⟩ := hQ'Q
  exact hminmax.elim (fun h => h₁.not_ge (h h₁.le)) (fun h => h₂.not_ge (h h₂.le))

/-- The zero-dimensional alternative in a standard smooth field chart
gives a discrete affine spectrum. -/
theorem affineSmoothFibre_discrete_of_relativeDimension_zero {K B : Type}
    [Field K] [CommRing B] [Algebra K B]
    [Algebra.IsStandardSmoothOfRelativeDimension 0 K B] :
    DiscreteTopology (PrimeSpectrum B) := by
  have hfin : Module.Finite K B := Algebra.FormallyUnramified.finite_of_free K B
  let : IsArtinianRing B := IsArtinianRing.of_finite K B
  infer_instance

/-- A closed mark in a connected curve has no discrete open neighbourhood. -/
theorem nonDiscrete_openMarkedCurve {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [PreconnectedSpace Y]
    {f : X → Y} (hf : Topology.IsOpenEmbedding f) (x : X)
    (hc : IsClosed ({f x} : Set Y)) (hd : topologicalKrullDim Y = 1) :
    ¬ DiscreteTopology X := by
  intro h
  have ho : IsOpen ({f x} : Set Y) := by
    rw [← Set.image_singleton]
    exact hf.isOpenMap _ (isOpen_discrete _)
  have hall : ({f x} : Set Y) = Set.univ :=
    (show IsClopen ({f x} : Set Y) from ⟨hc, ho⟩).eq_univ (Set.singleton_nonempty _)
  have hs : ∀ y : Y, y = f x := fun y =>
    Set.mem_singleton_iff.mp (hall.symm ▸ (Set.mem_univ y))
  have : Subsingleton Y := ⟨fun y z => (hs y).trans (hs z).symm⟩
  have hzero := topologicalKrullDim_zero_of_discreteTopology Y
  rw [hd] at hzero
  exact (by decide : ¬ ((1 : WithBot ℕ∞) ≤ 0)) hzero

end WP.AlgebraicGeometry.MarkedCurves
