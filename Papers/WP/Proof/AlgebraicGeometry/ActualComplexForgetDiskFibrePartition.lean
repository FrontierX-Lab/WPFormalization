import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetDiskSliceDiagonal

/-! A partition on the actual nearby fibre, represented on each of the original charts. -/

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

open Metric

variable {hr : 2 < 2 * g + n} {P : Pieces Y d} {Q : Pieces Z e}
    {F : Projection (stableSystem hr) Q P} {C : StableMarkedCurveFamily k g n}

namespace System

variable {j : Index Y} {x : Model d} (S : System F (P.curve j x))
    (R : P.Pairs) (hx : x ∈ (P j).coordinates.domain)


variable (he : e = d + 1) (hY : chartAtlas Y) (hZ : chartAtlas Z)
  [Smooth (P.curve j x).prestable.projection]


include R hx he hY hZ

variable [∀ a, SmoothOfRelativeDimension d (Y a).ground]

local notation "U" i => Patch.familyPoint (S.patch i) R hx he hY hZ
local notation "D" i => Patch.disk (S.patch i)

local notation "T" => motion S R hx he hY hZ

theorem fibre_partition :
    ∀ᶠ y in 𝓝 x, ∃ μ : Point (P.family j).family.prestable.curve → Fin S.size → ℝ,
      (∀ t : Rational ((P.family j).family.prestable.projection ≫ (P.family j).ground),
        t.val ≫ (P.family j).family.prestable.projection = (P j).coordinates.point y →
        ∑ i, μ t.val i = 1) ∧
      (∀ i z, (y, z) ∈ tsupport ((T).weight i i) →
        ∀ l, μ ((U i) (y, z)) l = (T).weight i l (y, z)) ∧
      ∀ t l, μ t l ≠ 0 → ∃ w ∈ ball (0 : ℂ) (D l).small.r,
        (U l) (y, w) = t ∧ (T).weight l l (y, w) = μ t l := by
  classical
  filter_upwards [S.nearby_disks R hx he hY hZ,S.nearby_weights R hx he hY hZ,
    S.slice_inner R hx he hY hZ,S.slice_diagonal R hx he hY hZ] with y hy hw hi hd
  let A (t : Point (P.family j).family.prestable.curve) (i : Fin S.size) (z : ℂ) :=
    (y, z) ∈ tsupport ((T).weight i i) ∧ (U i) (y, z) = t
  let μ (t : Point (P.family j).family.prestable.curve) (l : Fin S.size) :=
    if h : ∃ i z, A t i z then (T).weight h.choose l (y, h.choose_spec.choose) else 0
  have heq (i : Fin S.size) (z : ℂ) (hz : (y, z) ∈ tsupport ((T).weight i i))
      (l : Fin S.size) : μ ((U i) (y, z)) l = (T).weight i l (y, z) := by
    have h : ∃ r w, A ((U i) (y, z)) r w := ⟨i,z,hz,rfl⟩
    dsimp only [μ]
    rw [dite_eq_left h]
    exact hw _ _ l _ _ h.choose_spec.choose_spec.1 hz h.choose_spec.choose_spec.2
  refine ⟨μ,?_,heq,?_⟩
  · intro t ht
    obtain ⟨i,z,_,hz,hp,hs⟩ := hy t ht
    rw [← hz]
    simp only [heq i z (subset_tsupport _ hp.ne')]
    exact hs
  intro t l hl
  by_cases h : ∃ i z, A t i z
  · dsimp only [μ] at hl ⊢
    rw [dite_eq_left h] at hl ⊢
    obtain ⟨ha,hb⟩ := h.choose_spec.choose_spec
    obtain ⟨w,hw,he⟩ := hd _ l _ ha (subset_tsupport _ hl)
    have hn : (T).weight l l (y, w) ≠ 0 := he.symm ▸ hl
    exact ⟨w,hi l w (subset_tsupport _ hn),hw.trans hb,he⟩
  simp [μ,h] at hl

end System
end Fibre
end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
