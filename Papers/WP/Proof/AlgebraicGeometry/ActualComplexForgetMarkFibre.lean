import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetMarkTransverse
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetPatchLiftedChange
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneDiskNonvanishing
import Papers.WP.Proof.AlgebraicGeometry.ActualLinePowerRationalFrameNaturality

/-! The centre fibre embeds in the actual family over the chosen open. -/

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


namespace Patch

variable {j : Index Y} {x : Model d}
    (D : Patch F (P.curve j x)) (R : P.Pairs) (hx : x ∈ (P j).coordinates.domain)

local notation "J" => F.onIndex D.i
local notation "A" => R J j

variable {T : Scheme.{0}} (p : T ⟶ (P.family j).base)
    (s : Model d → Point T)
    (hs : ∀ᶠ y in 𝓝 x, s y ≫ p = (P j).coordinates.point y)
local notation "pr" => PointedPrestableFamily.projection
  (StableMarkedCurveFamily.prestable (StableMarkedFamilyOver.family (P.family j)))
local notation "t" => lifted D R hx p s hs

abbrev centrePoint (P : Pieces Y d) (j : Index Y) (x : Model d) := (P j).coordinates.point x
local notation "ξ" => centrePoint P j x
local notation "C₀" => Pieces.curve P j x
local notation "q" => pullback.snd pr ξ
local notation "m" => pullback.fst pr ξ

def fibreMap : (C₀).prestable.curve ⟶ pullback pr p :=
  pullback.lift m (q ≫ s x) (by
    rw [Category.assoc, hs.self_of_nhds]
    exact pullback.condition)

local notation "u" => fibreMap p s hs

theorem fibre_fst : (u) ≫ pullback.fst pr p = m := pullback.lift_fst _ _ _
theorem fibre_snd : (u) ≫ pullback.snd pr p = q ≫ s x := pullback.lift_snd _ _ _

include hx in
theorem fibre_mono : Mono (u) := by
  let a := (P j).coordinates.point x
  have h : a ≫ (P.family j).ground = 𝟙 _ := (P j).coordinates.ground_eq hx
  let _ : Mono a := mono_of_mono_fac h
  let _ : Mono (m) := inferInstanceAs (Mono (pullback.fst pr a))
  exact mono_of_mono_fac (fibre_fst p s hs)

theorem fibre_affine [IsOpenImmersion p] : IsAffineHom (u) := by
  let _ : IsAffine (P.family j).base := (P j).affine
  have hm : IsAffineHom (m) := by
    let _ : IsAffineHom ξ := isAffineHom_of_isAffine (X := k) (Y := (P.family j).base) _
    exact MorphismProperty.pullback_fst _ _ (inferInstance : IsAffineHom ξ)
  let _ : IsAffineHom ((u) ≫ pullback.fst pr p) := by rw [fibre_fst]; exact hm
  exact IsAffineHom.of_comp _ (pullback.fst pr p)

theorem fibre_at [IsOpenImmersion p] {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) D.disk.r) :
    (t) (D.a z) = D.disk.point z ≫ (u) := by
  apply (cancel_mono (pullback.fst pr p)).mp
  rw [Category.assoc, fibre_fst]
  exact (D.lifted_at R hx p s hs hz).1

end Patch
end Fibre

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
