import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneLiftOver

/-! Pass from a family reading to an intrinsic reading on the geometric fibre. -/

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


open Deligne.Split.Vanishing ArbitraryLogarithmic

local notation "P" => Scheme.Modules.pullback
local notation "α₀" => Scheme.ΓSpecIso (CommRingCat.of ℂ)
local notation "L" => actualStableCanonicalLogarithmicLine_arbitraryBase
local notation "K" => actualStableCanonicalModuleLine_arbitraryBase
local notation "A" => actualStableLogarithmicFiniteFrames_arbitraryBase
local notation "I" C => actualStableMarkedLogarithmicTwist_inclusion C (K C)

variable {hr : 2 < 2 * g + n} {C D : StableMarkedCurveFamily k g n}
    [Smooth C.prestable.projection] [Smooth D.prestable.projection] (a : D ⟶ C)
    (B : Lift hr C) (W : Lift hr D)
    (s : unit B.A.base ≅ markedCotangent B.A.family 0)
    (l : unit W.A.base ≅ markedCotangent W.A.family 0)

local notation "M₀" => actualStableCanonicalModuleLine_familyIso_arbitraryBase
    (F := C) (H := D) a
local notation "t" => Lift.point W ≫ Iso.hom (MarkedFamilyIso.iso a)

def FibreRead (i : Fin (A C).size) (w : ℂ) : Prop :=
  ∃ (h : IsIso ((P B.point).map (I C))) (E : (P B.point).obj (L C) ≅ unit k),
    letI := h
    Omega.Reads ((A C).frame i) B.point E ∧
      w = (α₀).hom (unitCoefficient ((asIso ((P B.point).map (I C)) ≪≫ E).inv ≫ derivative B s))

theorem FibreRead.recenter (v : k ⟶ C.prestable.curve)
    (hv : v ≫ C.prestable.projection = 𝟙 _) (heq : B.point = v)
    {i : Fin (A C).size} {w : ℂ} (hw : FibreRead B s i w) :
    ∃ (h : IsIso ((P v).map (I C))) (E : (P v).obj (L C) ≅ unit k),
      letI := h
      Omega.Reads ((A C).frame i) v E ∧
      w = (α₀).hom (unitCoefficient ((asIso ((P v).map (I C)) ≪≫ E).inv ≫
        intrinsic v hv B.contract heq ≫
          (Deligne.pulledFrame B.A.family B.x 0 s).inv)) := by
  subst v
  obtain ⟨h,E,he,hw⟩ := hw
  rw [derivative_intrinsic] at hw
  exact ⟨h,E,he,hw⟩

theorem mark_target_iso {X T : Scheme.{0}} {M L₀ : X.Modules} {N W : T.Modules}
    (f : T ⟶ X) (a : (P f).obj M ≅ N) (b : (P f).obj L₀ ≅ W)
    (u : M ⟶ L₀) (v : N ⟶ W) (y : k ⟶ T)
    (h : (P f).map u ≫ b.hom = a.hom ≫ v) [IsIso ((P (y ≫ f)).map u)] :
    IsIso ((P y).map v) := by
  have ht := Omega.inclusion_square f a b u v y h
  have hi : IsIso ((Scheme.Modules.pullbackComp y f).inv.app M ≫
      (P y).map a.hom ≫ (P y).map v) := by
    rw [ht]
    infer_instance
  have _ := IsIso.of_isIso_comp_left ((Scheme.Modules.pullbackComp y f).inv.app M)
    ((P y).map a.hom ≫ (P y).map v)
  exact IsIso.of_isIso_comp_left ((P y).map a.hom) ((P y).map v)

end Vertical

end Fibre

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
