import Papers.WP.Proof.AlgebraicGeometry.ActualPencilAffineProducts
import Papers.WP.Proof.AlgebraicGeometry.ActualPencilGradedFree

/-! Sections of each twist as matching pairs on the two affine charts. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Module
open WP.AlgebraicGeometry.CurveGenus WP.AlgebraicGeometry.MarkedCurves.PencilGrad
open scoped TensorProduct

namespace WP.AlgebraicGeometry.MarkedCurves.PencilLift.Variation

variable {K A D T ι : Type} [Field K] [CommRing A] [CommRing D] [CommRing T]
    [Algebra K A] [Algebra K D] [Algebra K T]
    (L : A →ₐ[K] T) (M : D →ₐ[K] T) (g : A)

def pairs (n : ℕ) : Submodule K (A × D) where
  carrier := {p | L p.1 = L g ^ n * M p.2}
  zero_mem' := by simp
  add_mem' := by
    rintro ⟨a,b⟩ ⟨c,d⟩ h k
    change L a = L g ^ n * M b at h
    change L c = L g ^ n * M d at k
    change L (a + c) = L g ^ n * M (b + d)
    rw [map_add, map_add, mul_add, h, k]
  smul_mem' := by
    rintro c ⟨a,b⟩ h
    change L a = L g ^ n * M b at h
    change L (c • a) = L g ^ n * M (c • b)
    rw [map_smul, map_smul, h, mul_smul_comm]

variable {x : ι → A} {y : ι → D} {f : D} {d : ι → ℕ}
    (a : Basis (ι × ℕ) K A) (ha : ∀ i n, a (i, n) = x i * g ^ n)
    (b : Basis (ι × ℕ) K D) (hb : ∀ i n, b (i, n) = y i * f ^ n)
    (hr : L g * M f = 1) (hx : ∀ i, L (x i) = L g ^ d i * M (y i))
    (hl : letI := L.toRingHom.toAlgebra; IsLocalization.Away g T)
    (hm : letI := M.toRingHom.toAlgebra; IsLocalization.Away f T)

include ha hb hr hx hl hm in
theorem window (n : ℕ) :
    Nonempty (Basis (Monomial d n) K (pairs L M g n)) := by
  let v (z : Monomial d n) : pairs L M g n :=
    ⟨(x z.val.1 * g ^ (n - (d z.val.1 + z.val.2)), b z.val), by
      rcases z with ⟨⟨i, k⟩, h⟩
      change d i + k ≤ n at h
      change L (x i * g ^ (n - (d i + k))) = L g ^ n * M (b (i,k))
      rw [hb, map_mul, map_mul, map_pow, map_pow, hx]
      have he : L g ^ n * M f ^ k = L g ^ d i * L g ^ (n - (d i + k)) := by
        rw [← pow_add, ← show d i + (n - (d i + k)) + k = n by omega,
          pow_add, mul_assoc, ← mul_pow, hr, one_pow, mul_one]
        congr 1
        omega
      rw [mul_left_comm (L g ^ n), he]
      ac_rfl⟩
  let proj := (LinearMap.snd K A D).comp (pairs L M g n).subtype
  have he : proj ∘ v = b ∘ Monomial.val := rfl
  have hli : LinearIndependent K v := by
    apply LinearIndependent.of_comp proj
    rw [he]
    exact b.linearIndependent.comp _ (fun _ _ h => Monomial.ext h)
  have hi : Function.Injective proj := by
    intro p q h
    apply Subtype.ext
    change p.val.2 = q.val.2 at h
    apply Prod.ext _ h
    apply WindowBound.injective a ha L hl
    rw [show L p.val.1 = _ from p.property, show L q.val.1 = _ from q.property, h]
  refine ⟨Basis.mk hli ?_⟩
  intro z _
  have hh := WindowBound.bounded b hb L M a ha hr hx hm z.val.1 z.val.2 n z.property
  suffices h : proj z ∈ Submodule.map proj (Submodule.span K (Set.range v)) by
    obtain ⟨w, hw, e⟩ := h
    exact hi e ▸ hw
  rw [Submodule.map_span, ← Set.range_comp, he]
  have hs := b.linearCombination_repr z.val.2
  rw [Finsupp.linearCombination_apply, Finsupp.sum] at hs
  change z.val.2 ∈ _
  rw [← hs]
  apply Submodule.sum_mem
  intro p hp
  have hw := le_of_not_gt fun h => Finsupp.mem_support_iff.mp hp (hh p h)
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨Monomial.mk p hw, rfl⟩)

end WP.AlgebraicGeometry.MarkedCurves.PencilLift.Variation
