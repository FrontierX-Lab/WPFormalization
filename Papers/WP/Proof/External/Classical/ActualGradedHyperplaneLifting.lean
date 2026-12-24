import Papers.WP.Proof.External.Classical.ActualUniformHyperplaneChains

/-! The degreewise kernel of restriction to a hyperplane determines
the chain condition upstairs. No surjectivity on sections is required. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open WP.AlgebraicGeometry WP.AlgebraicGeometry.MarkedCurves
open WP.AlgebraicGeometry.AffineH1 WP.AlgebraicGeometry.ProjectiveH1
open WP.AlgebraicGeometry.CurveGenus WP.Geometry.SectionConormal
open WP.Geometry.ModuleHomSheaf WP.Geometry.ModuleHomSheaf.Pullback

namespace WP.NefFoundations

open NativeCuts


namespace GradedSections

variable {K ι : Type} [Field K]

namespace System

variable {V U : System K ι}


structure Comparison (V U : System K ι) where
  map : ∀ n, V.obj n →ₗ[K] U.obj n
  comm : ∀ n i v, map (n + 1) (V.step n i v) = U.step n i (map n v)

namespace Comparison

variable (r : Comparison V U)

def image (D : V.Pieces) : U.Pieces := fun n => (D n).map (r.map n)

theorem image_mono : Monotone r.image := fun _ _ h n => Submodule.map_mono (h n)

theorem invariant_image {D : V.Pieces} (h : V.Invariant D) : U.Invariant (r.image D) := by
  intro n i v hv
  obtain ⟨w, hw, he⟩ := hv
  exact ⟨V.step n i w, h n i hw, (r.comm n i w).trans (congrArg (U.step n i) he)⟩

theorem lift_chain [Module.Finite K (V.obj 0)] (hu : U.ChainCondition) (i : ι)
    (he : ∀ n, Function.Exact (V.step n i) (r.map (n + 1))) : V.ChainCondition := by
  intro D hd hs
  let G (j k : ℕ) := (V.divide i)^[k] (D j)
  have h₁ : Monotone G := fun _ _ h k => (V.divide_mono i).iterate k (hd h)
  have h₂ : ∀ j, Monotone (G j) := fun j => (hs j).iterate_mono i
  obtain ⟨a, ha⟩ := finite_strip (V := V.obj 0) (fun j k => G j k 0)
    (fun _ _ h k => h₁ h k 0) (fun j _ _ h => h₂ j h 0)
  obtain ⟨b, hb⟩ := stabilize_strip hu (fun j k => r.image (G j k))
    (fun _ _ h k => r.image_mono (h₁ h k)) (fun j => r.image_mono.comp (h₂ j))
    (fun j k => r.invariant_image ((hs j).iterate i k))
  let N := max a b
  have hN : a ≤ N := le_max_left _ _
  have hN' : b ≤ N := le_max_right _ _
  refine ⟨N, fun j hj => le_antisymm (hd hj) ?_⟩
  have hh (n k : ℕ) : G j k n ≤ G N k n := by
    induction n generalizing k with
    | zero => exact ((ha j (hN.trans hj) k).symm.trans (ha N hN k)).le
    | succ n ih =>
      have hm := ((hb j (hN'.trans hj) k).symm.trans (hb N hN' k)).le
      intro x hx
      obtain ⟨y, hy, hyx⟩ := hm (n + 1) (show r.map (n + 1) x ∈ r.image (G j k) (n + 1)
        from ⟨x, hx, rfl⟩)
      obtain ⟨z, hz⟩ := (he n (x - y)).mp (by rw [map_sub, hyx, sub_self])
      have hd' : V.step n i z ∈ G j k (n + 1) := by
        rw [hz]
        exact (G j k _).sub_mem hx (h₁ hj k _ hy)
      have hv : z ∈ G j (k + 1) n := by
        unfold G
        rw [Function.iterate_succ_apply']
        exact hd'
      have hw := ih (k + 1) hv
      unfold G at hw
      rw [Function.iterate_succ_apply'] at hw
      have ht : V.step n i z ∈ G N k (n + 1) := hw
      rw [hz] at ht
      exact (G N k _).sub_mem_iff_left hy |>.mp ht
  exact fun n => hh n 0

end Comparison
end System
end GradedSections
end WP.NefFoundations
