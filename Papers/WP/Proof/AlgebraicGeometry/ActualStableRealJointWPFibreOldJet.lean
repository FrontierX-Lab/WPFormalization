import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPFibreRadial

/-! Nonvanishing of the ambient differential at a cusp by relabeling that marking. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter Metric
open scoped Manifold ContDiff Topology

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale ComplexEtale.Forget ComplexEtale.Forget.Fibre
open WP.Geometry.Prestable WP.Geometry.SectionConormal
open WP.Geometry.IntrinsicConormalMatching.Coherence
open WP.AlgebraicGeometry.CurveGenus Deligne Deligne.Retained Deligne.Retained.Valuation

local notation "K₀" => Spec (CommRingCat.of ℂ)
variable {g n : ℕ} (hr : 2 < 2 * g + n)
    {F G : StableMarkedCurveFamily K₀ g (n + 1)}
    [Smooth F.prestable.projection] [Smooth G.prestable.projection]

namespace Surface


open Vertical
variable {C : StableMarkedCurveFamily K₀ g n} [Smooth C.prestable.projection]
    (D : Disk C.prestable.projection) (q : C.prestable.curve)
local notation "M" => Deligne.Adjunction.atlas C
local notation "W" => ActualRelativeCanonicalModuleFrame.originalOpen (M q)

theorem jet_at_mark (j : Fin n) (hp : D.point 0 = C.prestable.marks j)
    (h : ⊤ ≤ D.point 0 ⁻¹ᵁ W) (t : Γ(C.prestable.curve, W))
    (ht : deriv (D.readOn t) 0 ≠ 0) :
    D.readOn (jetFunction (C := C) q t) 0 ≠ 0 := by
  cases n with
  | zero => exact Fin.elim0 j
  | succ n =>
    let T := relabelStableFamily C (Equiv.swap 0 j)
    let _ := Deligne.Adjunction.separated C
    let _ : Scheme.IsSeparated T.prestable.curve := Deligne.Adjunction.separated C
    have he : D.point 0 = T.prestable.marks 0 := by
      change _ = C.prestable.marks (Equiv.swap 0 j 0)
      rw [Equiv.swap_apply_left]
      exact hp
    let A : AtMark T := ⟨D, he⟩
    have hh : ⊤ ≤ T.prestable.marks 0 ⁻¹ᵁ ((Deligne.Adjunction.atlas C) q).originalOpen := by
      rw [← he]
      exact h
    obtain ⟨x, hx⟩ := Retained.Chart.inside T 0 (((Deligne.Adjunction.atlas C) q).originalOpen)
      (top_unique hh)
    let a := Deligne.Adjunction.pointAdjunction C (T.prestable.marks 0)
      (T.prestable.section_eq 0)
    let r : unit K₀ ≅ markedCotangent T 0 :=
      (a ≪≫ Omega.frame (Deligne.Adjunction.atlas C) q (T.prestable.marks 0) hh).symm
    have hj := open_jet A x r (Deligne.Adjunction.atlas C) q a (Deligne.Adjunction.point_along C
      (T.prestable.marks 0) (T.prestable.section_eq 0)) hh hx t
    have hu := left_ne_zero_of_mul (left_ne_zero_of_mul (hj.symm.trans_ne ht))
    rw [D.readOn_eq _ h]
    revert h
    rw [he]
    exact fun _ => hu

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
