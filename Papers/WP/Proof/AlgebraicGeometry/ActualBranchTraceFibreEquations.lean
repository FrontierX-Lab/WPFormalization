import Papers.WP.Proof.AlgebraicGeometry.ActualBranchTraceSpecialize
import Papers.WP.Proof.AlgebraicGeometry.ActualBranchTracePoints
/-! The local trace bounds imply normalization or exactly the pairwise jumps. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Function Module

namespace WP.AlgebraicGeometry.MarkedCurves.BranchTrace

variable {K B C : Type} [Field K] [CommRing B] [CommRing C] [Algebra K B] [Algebra K C]

variable {S : Type} [CommRing S] [Algebra K S] [Algebra S B] [IsScalarTower K S B]
    (ρ : S →ₐ[K] K)

variable [IsDomain S] [Algebra S C] [IsScalarTower K S C] [Free S B] [Free S C]
    [Module.Finite S B] [Module.Finite S C] [IsAlgClosed K] (j : B →ₐ[S] C) (hj : Injective j)
    {d : S} (hd : d ≠ 0) (hc : ∀ c, d • c ∈ j.toLinearMap.range)
    {t : S} (hk : ∀ r, ρ r = 0 ↔ ∃ y, t * y = r) (ht : t ≠ 0)

include hj hd hc hk ht

theorem smooth_equations [CharZero K]
    (h : ∀ f : Dual S B, ∃ x, ∀ y, Algebra.trace S B (x * y) = t * f y) :
    Bijective j := by
  let _ := over_finite (B := B) ρ
  let v : Over ρ B → B →ₐ[K] K := fun z => z.val
  exact ⟨hj,smooth_criterion ρ j hj hd hc v (fun u hu => ⟨⟨u,hu⟩,rfl⟩) hk ht
    Subtype.val_injective (fun z => z.property) h⟩

theorem node_equations {q : B} (hq : q ^ 2 = (algebraMap S B t) ^ 2)
    (h : Clears S q) (w : Over ρ B × Bool → C →ₐ[K] K)
    (hw : Injective w) (he : ∀ p b, w p (j b) = p.1.val b) :
    ∀ c : C, (∃ b, j b = c) ↔ ∀ z, w (z,true) c = w (z,false) c := by
  let _ := over_finite (B := B) ρ
  let _ := Fintype.ofFinite (Over ρ B)
  let v : Over ρ B → B →ₐ[K] K := fun z => z.val
  exact (node_criterion ρ j hj hd hc v (fun u hu => ⟨⟨u,hu⟩,rfl⟩) hk ht hq h w hw he).2

end WP.AlgebraicGeometry.MarkedCurves.BranchTrace
