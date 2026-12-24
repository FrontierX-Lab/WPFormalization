import Mathlib.RingTheory.Etale.Kaehler
import Mathlib.RingTheory.Spectrum.Prime.Basic

/-! Original differentials generate on the actual étale source. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1100000

open Algebra KaehlerDifferential TensorProduct

namespace WP.AlgebraicGeometry

variable {K A B : Type} [CommRing K] [CommRing A] [CommRing B]
  [Algebra K A] [Algebra K B] [Algebra A B] [IsScalarTower K A B]
  [Algebra.FormallyEtale A B]

/-- The differentials of the original affine curve coordinates span the
actual cotangent module after the étale chart. -/
theorem actualEtale_originalDifferentials_span :
    Submodule.span B (Set.range fun a : A => D K B (algebraMap A B a)) = ⊤ := by
  let W := Submodule.span B (Set.range fun a : A => D K B (algebraMap A B a))
  let f := KaehlerDifferential.map K K A B
  have ha (x : Ω[A⁄K]) : f x ∈ W := by
    suffices h : (⊤ : Submodule A Ω[A⁄K]) ≤ (W.restrictScalars A).comap f from h (by trivial)
    rw [← KaehlerDifferential.span_range_derivation K A, Submodule.span_le]
    rintro _ ⟨x, rfl⟩
    change f (D K A x) ∈ W
    rw [KaehlerDifferential.map_D]
    exact Submodule.subset_span ⟨x, rfl⟩
  have ht (y : B ⊗[A] Ω[A⁄K]) : KaehlerDifferential.mapBaseChange K A B y ∈ W := by
    refine TensorProduct.inductionOn y ?_ ?_
    · intro a x
      rw [KaehlerDifferential.mapBaseChange_tmul]
      exact W.smul_mem a (ha x)
    · intro x y hx hy
      rw [map_add]
      exact W.add_mem hx hy
  refine top_unique fun x _ => ?_
  obtain ⟨y, rfl⟩ := (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale K A B).surjective x
  exact ht y

/-- A lifted point on a smooth one-dimensional actual chart sees a
nonvanishing differential of a coordinate from the original affine curve. -/
theorem actualEtale_originalDifferential_notMem
    (e : Ω[B⁄K] ≃ₗ[B] B) (p : PrimeSpectrum B) :
    ∃ a : A, e (D K B (algebraMap A B a)) ∉ p.asIdeal := by
  by_contra! h
  let W : Submodule B Ω[B⁄K] := Submodule.comap e.toLinearMap (p.asIdeal : Submodule B B)
  have hW : (⊤ : Submodule B Ω[B⁄K]) ≤ W := by
    rw [← actualEtale_originalDifferentials_span (K := K) (A := A) (B := B), Submodule.span_le]
    rintro _ ⟨x, rfl⟩
    exact h x
  have h₁ : e (e.symm 1) ∈ p.asIdeal := hW (by trivial)
  rw [LinearEquiv.apply_symm_apply] at h₁
  exact p.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h₁ isUnit_one)

end WP.AlgebraicGeometry
