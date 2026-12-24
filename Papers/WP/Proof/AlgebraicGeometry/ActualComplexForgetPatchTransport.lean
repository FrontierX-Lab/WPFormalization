import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetFreshTransport

/-! The cotangent transformation on two patches above the very same old point. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget

open WP.Geometry.Prestable WP.Geometry.Cohomology Pieces StableMarkedFamilyOver
open Clutch.Contract Filter
open scoped _root_.Topology ContDiff
local notation "k" => Spec (CommRingCat.of ℂ)

variable {g n d e : ℕ} {ι κ : Type} {Y : ι → Family g n} {Z : κ → Family g (n + 1)}

namespace Fibre

open Tail SepTree.Cutting


namespace Patch

open Vertical Deligne.Adjunction Metric
local notation:max "aff " R:max => Spec (CommRingCat.of R)

variable {hr : 2 < 2 * g + n} {P : Pieces Y d} {Q : Pieces Z e}
    {F : Projection (stableSystem hr) Q P} {C : StableMarkedCurveFamily k g n}
    [Smooth C.prestable.projection] (D : Patch F C)


variable (E : Patch F C) (r s : C.prestable.curve)

set_option maxHeartbeats 1100000 in
-- The marked isomorphism belongs to the fixed fibre, so it transports both contractions.
theorem scalar_transport {z t : ℂ} (hz : z ∈ closedBall (0 : ℂ) D.disk.r)
    (ht : t ∈ closedBall (0 : ℂ) E.disk.r) (he : D.disk.point z = E.disk.point t)
    (h : ⊤ ≤ D.disk.point z ⁻¹ᵁ (((atlas C) r).originalOpen ⊓ ((atlas C) s).originalOpen))
    (c : ℂ) (hc : letI := separated C
                  c = actualMarkedOpenEvaluation (D.disk.point z) _ h
                    (SignedDegree.coefficient (atlas C) inf_le_left inf_le_right)) :
    ∃ a : Q.curve D.i (D.a z) ⟶ Q.curve E.i (E.a t),
      (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom
        (markedCotangentTransition a 0 ((Q D.i).frames 0) ((Q E.i).frames 0)).val *
          (D.scalar r z * c) = E.scalar s t := by
  let _ := separated C
  let B := overPoint F D.i D.u (D.lands z) (D.projects z hz)
  let A := overPoint F E.i E.u (E.lands t) (E.projects t ht)
  have hB : B.point = D.disk.point z := D.position z hz
  have hA : A.point = E.disk.point t := E.position t ht
  have h₁ : B.point = A.point := hB.trans (he.trans hA.symm)
  obtain ⟨a,ha,_⟩ := (B.point_iff A).mp h₁
  have hl : ⊤ ≤ B.point ⁻¹ᵁ (((atlas C) r).originalOpen ⊓ ((atlas C) s).originalOpen) :=
    hB.symm ▸ h
  have hr : ⊤ ≤ B.point ⁻¹ᵁ ((atlas C) r).originalOpen := fun x hx => (hl hx).1
  have hs : ⊤ ≤ B.point ⁻¹ᵁ ((atlas C) s).originalOpen := fun x hx => (hl hx).2
  have hs' : ⊤ ≤ A.point ⁻¹ᵁ ((atlas C) s).originalOpen := h₁ ▸ hs
  have hc' : c = actualMarkedOpenEvaluation B.point _ hl
      (SignedDegree.coefficient (atlas C) inf_le_left inf_le_right) := by
    revert hl
    rw [hB]
    exact fun _ => hc
  refine ⟨a,?_⟩
  rw [D.scalar_eq r z (D.projects z hz) hr,E.scalar_eq s t (E.projects t ht) hs',hc',
    mul_comm (number B _ _ _),← number_transition B ((Q D.i).frames 0) r hr s hs hl]
  exact transport_number B ((Q D.i).frames 0) A ((Q E.i).frames 0) s a ha hs hs'

end Patch


end Fibre

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
