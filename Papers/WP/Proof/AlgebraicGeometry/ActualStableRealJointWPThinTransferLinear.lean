import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPThinTransferPower

/-! Uniqueness and linearity of the extension to all chart domains. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open WP.External.TopPairing (insertionCoeff)

namespace Sparse

open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter
open scoped _root_.Topology ContDiff
open ComplexEtale Pieces Forget Forget.Descent
open Collision (stable_succ)

namespace Transfer

variable {g n d k : ℕ} {ι : Type} {Y : ι → Family g n}
    {P : Pieces Y d} {R : P.Pairs} {i j : Index Y}
local notation "V" => RealModel d
local notation "c" => complexify d
local notation "D" => realDiagram R


variable {f h : RealModel d → RealModel d} {x : RealModel d}


variable {Q : Pieces Y d} {S : Q.Pairs}
local notation "U" => realDiagram S
local notation "W" => OpenSmoothChartArrows.ModelForm (RealModel d)


variable (H : Inside R S) (w : (realDiagram R).forms k)

theorem unique (v : (U).forms k)
    (hv : ∀ i x, x ∈ (D).chart i → w.val i x = v.val i x) : extend H w = v := by
  apply Subtype.ext
  funext i x
  by_cases hx : x ∈ (U).chart i
  · obtain ⟨j,u,hu⟩ := path_to H hx
    have hh := hu.self_of_nhds
    have he : ∀ᶠ z in 𝓝 x, Rel Q i j (id z) (u z) := by
      filter_upwards [hh.2.2] with z hz
      rw [Rel,← H.same,← H.same]
      exact hz
    have ht := transfer S v (f := id) contDiffAt_id hh.1 hx (H.sub _ hh.2.1) he
    rw [fderiv_id] at ht
    change value H w i x = _
    rw [value_read H w hx hh,hv _ _ hh.2.1]
    exact ht.symm
  rw [(extend H w).property.2.1 _ _ hx,v.property.2.1 _ _ hx]

def promote : (D).closedForms k →ₗ[ℝ] (U).closedForms k where
  toFun := close H
  map_add' a b := by
    apply Subtype.ext
    refine unique H _ _ (fun i x hx => ?_)
    exact congrArg₂ (· + ·) (value_inside H a.val hx).symm (value_inside H b.val hx).symm
  map_smul' r a := by
    apply Subtype.ext
    refine unique H _ _ (fun i x hx => ?_)
    exact congrArg (r • ·) (value_inside H a.val hx).symm

end Transfer

end Sparse

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
