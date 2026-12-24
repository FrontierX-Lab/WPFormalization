import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetDerivativeDisjoint
import Papers.WP.Proof.AlgebraicGeometry.ActualClutchCollisionZero

/-! The zero locus equals the actual pointwise collision locus on the stable atlas. -/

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

namespace Projection

open Forget.Derivative WP.Geometry.SectionConormal Collision

variable {P : Pieces Y d} {Q : Pieces Z e} {H : DropSystem g n}
    (F : Projection H Q P) {S : Q.Pairs} (R : P.Pairs)

open WP.Geometry.IntrinsicConormalMatching.Coherence

private theorem not_zero_iso {M N : Scheme.Modules k} {f : M ⟶ N} (e : unit k ≅ N)
    (hf : f = 0) (hi : IsIso f) : False := by
  have h : 𝟙 N = (0 : N ⟶ N) := by
    have ht := IsIso.inv_hom_id f
    rw [← ht]
    exact (congrArg (inv f ≫ ·) hf).trans (comp_zero)
  have hu : 𝟙 (unit k) = 0 := by rw [← e.hom_inv_id,← Category.comp_id e.hom,h,comp_zero,zero_comp]
  have hh : (1 : Γ(k, ⊤)) = 0 := congrArg unitCoefficient hu
  have ht := congrArg (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom.hom hh
  rw [map_one,map_zero] at ht
  exact one_ne_zero ht

variable (hr : 2 < 2 * g + n) (F' : Projection (stableSystem hr) Q P)

theorem zero_iff (i : Index Z) (t : Fin n) {x : Model e} (hx : x ∈ (Q i).coordinates.domain) :
    F'.density i t x = 0 ↔ collides (stableSystem hr) Q i t x := by
  refine ⟨F'.zero_collides hr i t hx,?_⟩
  intro h
  by_contra hn
  have hs := (F'.nonzero_iff i t hx).mp hn
  let _ := reduced_piece Q i
  let y := (Q i).coordinates.point x
  have he := collision_zero (Q.family i) hr t y h
  exact not_zero_iso (framePullback y ((Q i).frames t.succ)) he hs

end Projection


end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
