import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPThickPair

/-! Pull the trinion cotangent frame along a rational pair projection. -/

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



namespace Tail


open SepTree.Cutting
open WP.Geometry.SectionConormal WP.Geometry.SectionConormal.Comparison
local notation "P" => Scheme.Modules.pullback


variable (C : StableMarkedCurveFamily k 0 3) (A : Family 0 (n + 1))
    [IsAffine A.base] [IsReduced A.base] (x : Point A.base)

open WP.Geometry.SectionConormal.BaseChange WP.Geometry.IntrinsicConormalMatching.Coherence
open WP.Geometry.ModuleHomSheaf.Pullback
open Fibre.MarkDisk StableReal.Joint StableReal.Joint.Surface
open Deligne Deligne.Sections Deligne.Retained Deligne.Retained.Valuation

variable (s : unit k ≅ markedCotangent C 0)
    (r : unit A.base ≅ markedCotangent A.family 0)
    (q : A.family.prestable.curve ⟶ C.prestable.curve)
    (he : A.family.prestable.marks 0 ≫ q = A.ground ≫ C.prestable.marks 0)

local notation "σ" => C.prestable.marks 0
local notation "η" => A.family.prestable.marks 0
local notation "e₀" => Iso.hom (Scheme.ΓSpecIso (CommRingCat.of ℂ))

omit [IsAffine A.base] [IsReduced A.base]


def scalar : Γ(A.base, ⊤) :=
  unitCoefficient (Derivative.image (σ) (η) s q A.ground he ≫ r.inv)

theorem nonzero (hi : IsIso ((P x).map (conormalMap (σ) (η) q A.ground he))) :
    complexPointEval x (scalar C A s r q he) ≠ 0 := by
  apply (Derivative.value_iff _ x).mpr
  unfold Derivative.image
  rw [Functor.map_comp,Functor.map_comp]
  infer_instance

variable (y : Point A.base) (hy : y ≫ A.ground = 𝟙 _)
local notation "G" => cartesianStableFamily A.family y
local notation "τ" => PointedPrestableFamily.marks (StableMarkedCurveFamily.prestable (G)) 0
local notation "f" => pullback.fst A.family.prestable.projection y

theorem scalar_value (h : (τ) ≫ f ≫ q = 𝟙 k ≫ (σ)) (hy : y ≫ A.ground = 𝟙 _) :
    complexPointEval y (scalar C A s r q he) =
      e₀ (unitCoefficient (Derivative.image (σ) (τ) s (f ≫ q) (𝟙 k) h ≫
        (fibreFrame y r).inv)) := by
  have ht : (τ) ≫ f = y ≫ (η) :=
    cartesianMarks_fst _ _ _ A.family.prestable.section_eq 0
  have ha := Derivative.image_scale y (conormalMap _ _ f y ht)
    (Derivative.image (σ) (η) s q A.ground he) r
  unfold Derivative.image at ha
  rw [paste_frame_eq _ _ _ _ _ he _ _ ht s rfl hy h] at ha
  change Derivative.scalar y _ ≫ (fibreFrame y r).hom = _ at ha
  change e₀ (y.appTop (unitCoefficient _)) = _
  rw [← Derivative.scalar_value]
  unfold Derivative.image
  rw [← (Iso.eq_comp_inv _).mpr ha]

end Tail
end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
