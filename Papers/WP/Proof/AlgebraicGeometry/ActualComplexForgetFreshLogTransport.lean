import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetOpenSame
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetFreshForced

/-! Compare two readings at the same point of one marked fibre. -/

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


local notation "omegaBase" => actualStableCanonicalModuleLine_baseChangeIso_arbitraryBase

variable {hr : 2 < 2 * g + n} {R : Type} [CommRing R]
    (C : StableMarkedCurveFamily (aff R) g n) [Smooth C.prestable.projection]
    (z : k ⟶ aff R)
    (B : Lift hr (cartesianStableFamily C z))
    (s : unit B.A.base ≅ markedCotangent B.A.family 0)
local notation "Z₁" => cartesianStableFamily C z
local notation "d₁" => pullback.fst C.prestable.projection z
local notation "u₁" => B.point ≫ d₁

open Deligne.MarkTest Deligne.Split.Vanishing
local notation "L₁" => actualStableCanonicalLogarithmicLine_arbitraryBase C
local notation "ι₁" => actualStableMarkedLogarithmicTwist_inclusion C (K C)
local notation "𝒜" => actualStableLogarithmicFiniteFrames_arbitraryBase C
local notation "𝒪" => charts C
local notation "α" => Scheme.ΓSpecIso (CommRingCat.of ℂ)

variable (D : Lift hr (cartesianStableFamily C z))
    (l : unit D.A.base ≅ markedCotangent D.A.family 0)

theorem logNumber.transport {i : Fin (𝒜).size} {v w : ℂ}
    (hi : inFrame C (u₁) i) (ht : B.point = D.point)
    (hv : logNumber C z B s i v) (hw : logNumber C z D l i w) :
    ∃ a : B.source ⟶ D.source, (α).hom (markedCotangentTransition a 0 s l).val * v = w := by
  let _ := separated C
  let _ : Smooth (Z₁).prestable.projection :=
    inferInstanceAs (Smooth (pullback.snd C.prestable.projection z))
  obtain ⟨a,ha,_⟩ := (B.point_iff D).mp ht
  obtain ⟨hI,E,hE,rfl⟩ := hv
  obtain ⟨hJ,F,hF,rfl⟩ := hw
  let f := asIso ((Pbk (D.point ≫ d₁)).map ι₁) ≪≫ F
  have h := congrArg (· ≫ d₁) ht
  have he := Omega.Reads.same _ hE hF hi h ι₁
  refine ⟨a,?_⟩
  rw [he,recenter C z B s D.point D.section_eq f ht h]
  have h' := recenter C z D l D.point D.section_eq f rfl rfl
  rw [show (Scheme.Modules.pullbackCongr rfl).app (K C) =
    Iso.refl ((Pbk (D.point ≫ d₁)).obj (K C)) from rfl,Iso.refl_trans] at h'
  exact (transport_centered C z B s D.point D.section_eq f D l ht rfl a ha).trans h'.symm

end Vertical
end Fibre
end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
