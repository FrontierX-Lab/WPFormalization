import Papers.WP.Proof.AlgebraicGeometry.ActualBranchTraceNormalizeChart
/-! The smooth and split-node alternatives for a finite projection of an affine curve. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Function Module TensorProduct

namespace WP.AlgebraicGeometry.MarkedCurves.BranchTrace

variable {A S : Type} [CommRing A] [CommRing S] [Algebra A S] (M : Submonoid A)
    [IsLocalization M S]

variable {D B : Type} [CommRing D] [CommRing B]
    [Algebra A D] [Algebra D B] [Algebra A B] [Algebra S B]
    [IsScalarTower A D B] [IsScalarTower A S B]
    [IsLocalization (Algebra.algebraMapSubmonoid D M) B]

variable {E : Type} [CommRing E] [Algebra A E] [Algebra D E] [IsScalarTower A D E]
    [Algebra E (FractionRing D)] [IsIntegralClosure E D (FractionRing D)]
    [IsScalarTower D E (FractionRing D)]
    [Module.Finite A D] [Module.IsTorsionFree A D] [IsReduced D]
    [IsDomain A] [IsPrincipalIdealRing A] [CharZero A] (ha : Injective (algebraMap A S))

attribute [local instance] Algebra.TensorProduct.rightAlgebra
local notation "T" => S ⊗[A] E

open _root_.AlgebraicGeometry WP.Geometry.Prestable

variable {K : Type} [Field K] [IsAlgClosed K] [Algebra K A] [Algebra K S]
    [Algebra K D] [Algebra K E] [Algebra K B]
    [IsScalarTower K A S] [IsScalarTower K A E] [IsScalarTower K D E]
    [IsScalarTower K S B] [IsScalarTower K D B] [IsDomain S]
    (ρ : S →ₐ[K] K) {t : S} (hk : ∀ r, ρ r = 0 ↔ ∃ y, t * y = r) (ht : t ≠ 0)
    [SmoothOfRelativeDimension 1 (Spec.algebraMap K E)]

include E M ha hk ht

set_option maxHeartbeats 1400000 in
-- The finite flat normalization and all denominators are constructed internally.
theorem curve_geometry [Nontrivial D] [CharZero K] [Algebra.FiniteType K A]
    (h : (∀ f : Dual S B, ∃ x, ∀ y, Algebra.trace S B (x * y) = t * f y) ∨
      ((∃ q : B, q ^ 2 = (algebraMap S B t) ^ 2 ∧ Clears S q) ∧
        ∀ z : Over ρ B, IntegralCover.TwoBranches
          (RingHom.ker (z.val.comp (IsScalarTower.toAlgHom K D B)).toRingHom)))
    (z : Over ρ B) :
    let p := rational (z.val.comp (IsScalarTower.toAlgHom K D B))
    SmoothAt (Spec.algebraMap K D) p ∨ Nonempty (NodeNeighbourhood (Spec.algebraMap K D) p) := by
  obtain ⟨hf,hi,hb,hb',hc,hc',j,hj,he,d,hd,hd'⟩ :=
    normalize_chart (D := D) (B := B) (E := E) M ha
  let i := IsScalarTower.toAlgHom K D E
  let U := Algebra.algebraMapSubmonoid D M
  let _ : IsLocalization (U.map i.toRingHom) (T) := by
    change IsLocalization (U.map (IsScalarTower.toAlgHom A D E)) (T)
    unfold U
    rw [Algebra.algebraMapSubmonoid_map_eq]
    infer_instance
  have hi' : i.toRingHom.Finite := by
    have hf' : (algebraMap A E).Finite := RingHom.finite_algebraMap.mpr hf
    rw [IsScalarTower.algebraMap_eq A D E] at hf'
    exact RingHom.Finite.of_comp_finite hf'
  let _ : IsScalarTower K E (T) := .of_algebraMap_eq fun k => by
    rw [IsScalarTower.algebraMap_apply K S (T), IsScalarTower.algebraMap_apply K A S,
      ← IsScalarTower.algebraMap_apply A S (T), IsScalarTower.algebraMap_apply K A E,
      ← IsScalarTower.algebraMap_apply A E (T)]
  rcases h with h | ⟨⟨q,hq,h⟩,hp⟩
  · exact Or.inl (smooth_geometry ρ j hj hd hd' hk ht i U he hi hi' h z)
  · let _ : IsNoetherianRing D :=
      isNoetherian_of_tower A (inferInstance : IsNoetherian A D)
    let _ : Algebra.FiniteType K E := Algebra.FiniteType.trans (S := A)
      inferInstance inferInstance
    exact Or.inr (node_geometry ρ j hj hd hd' hk ht i U he hi hi'
      (fun P _ => IntegralCover.normalization_domain D P) hq h hp z)

end WP.AlgebraicGeometry.MarkedCurves.BranchTrace
