import Papers.WP.Proof.AlgebraicGeometry.ActualBranchTraceEtaleQuadratic
import Papers.WP.Proof.AlgebraicGeometry.ActualBranchNodeProjection

/-! The generic trace criterion for a finite cover of the actual split node chart. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Module Function TensorProduct

namespace WP.AlgebraicGeometry.MarkedCurves.BranchTrace

open WP.AlgebraicGeometry.UniversalSmoothing WP.Geometry.NodeAlgebra
open NodeLaurent Polynomial IntegralCover

variable {R : Type} [CommRing R] (d : R)

theorem node_span (S : Type) [CommRing S] [Algebra R S] [Algebra S (NodeRing R d)]
    [IsScalarTower R S (NodeRing R d)]
    (s : S) (hs : algebraMap S (NodeRing R d) s = nodeX d + nodeY d) :
    Submodule.span S ({1, nodeX d} : Set (NodeRing R d)) = ⊤ := by
  let B := NodeRing R d
  let M := Submodule.span S ({1, nodeX d} : Set B)
  have hd : algebraMap S B (algebraMap R S d) = nodeX d * nodeY d := by
    rw [← IsScalarTower.algebraMap_apply R S B, node_product]
  have hm : Submodule.span R (Set.range (nodeBasis R d)) ≤ M.restrictScalars R := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    obtain ⟨n, hn⟩ := Int.eq_nat_or_neg i
    rcases hn with rfl | rfl
    · rw [nodeBasis_apply, axisMonomial_nat, map_pow]
      exact (quadratic_powers hs hd n).1
    · rw [nodeBasis_apply, axisMonomial_neg_nat, map_pow]
      exact (quadratic_powers hs hd n).2
  rw [Module.Basis.span_eq] at hm
  have ht : M = ⊤ := top_unique
    (fun x _ => hm (show x ∈ (⊤ : Submodule R B) from trivial))
  exact ht

variable {P A L B : Type} [CommRing P] [CommRing A] [CommRing L] [CommRing B]
    [Algebra P A] [Algebra P L] [Algebra L B] [Algebra (L ⊗[P] A) B]
    [IsScalarTower L (L ⊗[P] A) B]

theorem span_extension (x : A) (hx : Submodule.span P ({1, x} : Set A) = ⊤)
    (b : L ⊗[P] A) :
    algebraMap (L ⊗[P] A) B b ∈ Submodule.span L
      ({1, algebraMap (L ⊗[P] A) B (1 ⊗ₜ[P] x)} : Set B) := by
  let j := algebraMap (L ⊗[P] A) B
  let M := Submodule.span L ({1, j (1 ⊗ₜ[P] x)} : Set B)
  let f : A →ₗ[P] (L ⊗[P] A) := TensorProduct.mk P L A 1
  let g := IsScalarTower.toAlgHom L (L ⊗[P] A) B
  have hm (a) : j (1 ⊗ₜ[P] a) ∈ M := by
    have ha : a ∈ Submodule.span P ({1, x} : Set A) := by rw [hx]; trivial
    induction ha using Submodule.span_induction with
    | mem z hz =>
      rcases hz with rfl | hz
      · change j 1 ∈ M
        rw [map_one]
        exact Submodule.subset_span (by simp)
      obtain rfl : z = x := hz
      exact Submodule.subset_span (by simp)
    | add u v _ _ hu hv => rw [tmul_add,map_add]; exact M.add_mem hu hv
    | zero => rw [tmul_zero,map_zero]; exact M.zero_mem
    | smul r z _ hz =>
      change g (f (r • z)) ∈ M
      rw [map_smul,← IsScalarTower.algebraMap_smul L,map_smul]
      exact M.smul_mem _ hz
  induction b using TensorProduct.inductionOn with
  | add _ _ hu hv => rw [map_add]; exact M.add_mem hu hv
  | tmul l a =>
    have he : l ⊗ₜ[P] a = l • ((1 : L) ⊗ₜ[P] a) := by
      rw [smul_tmul', smul_eq_mul,mul_one]
    change g (l ⊗ₜ[P] a) ∈ M
    rw [he,map_smul]
    exact M.smul_mem l (hm a)

end WP.AlgebraicGeometry.MarkedCurves.BranchTrace
