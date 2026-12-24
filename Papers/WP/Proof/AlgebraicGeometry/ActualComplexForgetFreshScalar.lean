import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetValue
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetCanonicalSpecialise
import Papers.WP.Proof.AlgebraicGeometry.ActualDelignePointAdjunction
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetFibrePatch

/-! The scalar of the actual fresh cotangent section in the old canonical frame. -/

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

namespace Vertical

open WP.Geometry.SectionConormal WP.Geometry.SectionConormal.Comparison
open WP.Geometry.SectionConormal.BaseChange WP.Geometry.IntrinsicConormalMatching.Coherence
open StableReal.OneMarked SepTree SepTree.AxisChart
local notation:max "aff " R:max => Spec (CommRingCat.of R)


open WP.Geometry.ModuleHomSheaf.UnitPullback Position
open Deligne.Adjunction

local notation "Pbk" => Scheme.Modules.pullback
local notation "K" => actualStableCanonicalModuleLine_arbitraryBase


variable {hr : 2 < 2 * g + n} {C : StableMarkedCurveFamily k g n}
    [Smooth C.prestable.projection]

def change (hr : 2 < 2 * g + n) {A : Family g (n + 1)} [IsAffine A.base] [IsReduced A.base]
    (s : unit A.base ≅ markedCotangent A.family 0) : conormal (mark hr A) ⟶ unit A.base :=
  (Scheme.Modules.pullbackId A.base).inv.app (conormal (mark hr A)) ≫
    conormalMap (mark hr A) (A.family.prestable.marks 0) (drop hr A).c (𝟙 _)
    (Category.id_comp _).symm ≫ s.inv

variable (B : Lift hr C)

def oldIso :
    (Pbk B.x).obj (conormal (mark hr B.A)) ≅ (Pbk B.point).obj (K C) := by
  let _ : IsIso (conormalMap (mark hr B.A) B.point B.previous B.x B.marked_square.w) :=
    previous_iso B
  exact asIso (conormalMap (mark hr B.A) B.point B.previous B.x B.marked_square.w) ≪≫
    pointAdjunction C B.point B.section_eq

def derivative (s : unit B.A.base ≅ markedCotangent B.A.family 0) :
    (Pbk B.point).obj (K C) ⟶ unit k :=
  Omega.value (change hr s) (oldIso B)

def number (s : unit B.A.base ≅ markedCotangent B.A.family 0)
    (r : C.prestable.curve) (h : ⊤ ≤ B.point ⁻¹ᵁ ((atlas C) r).originalOpen) : ℂ :=
  letI := separated C
  (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom
    (Omega.read (atlas C) r B.point h (derivative B s))

end Vertical

namespace Patch

open Vertical Deligne.Adjunction

variable {hr : 2 < 2 * g + n} {P : Pieces Y d} {Q : Pieces Z e}
    {F : Projection (stableSystem hr) Q P} {C : StableMarkedCurveFamily k g n}
    [Smooth C.prestable.projection] (D : Patch F C)

open scoped Classical in
def scalar (r : C.prestable.curve) (z : ℂ) : ℂ :=
  if e : F.onChart D.i (D.a z) = D.x then
    let B := overPoint F D.i D.u (D.lands z) e
    if h : ⊤ ≤ B.point ⁻¹ᵁ ((atlas C) r).originalOpen then
      number B ((Q D.i).frames 0) r h
    else 0
  else 0

theorem scalar_eq (r : C.prestable.curve) (z : ℂ) (h : F.onChart D.i (D.a z) = D.x)
    (hr : ⊤ ≤ (overPoint F D.i D.u (D.lands z) h).point ⁻¹ᵁ ((atlas C) r).originalOpen) :
    D.scalar r z = number (overPoint F D.i D.u (D.lands z) h) ((Q D.i).frames 0) r hr := by
  simp only [scalar, dite_eq_left h, dite_eq_left hr]

end Patch

end Fibre

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
