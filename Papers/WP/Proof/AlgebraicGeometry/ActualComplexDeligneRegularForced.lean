import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetFreshForced
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneRegularReading

/-! Determine the logarithmic frame reading on an individual smooth fibre. -/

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
    (C : StableMarkedCurveFamily (aff R) g n)
    (z : k ⟶ aff R) [Smooth (cartesianStableFamily C z).prestable.projection]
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

theorem logFibre.unique {i : Fin (𝒜).size} {v w : ℂ} (hi : inFrame C (u₁) i)
    (hv : logFibre C z B s i v) (hw : logFibre C z B s i w) : v = w := by
  obtain ⟨hI, E, he, rfl⟩ := hv
  obtain ⟨_, F, hf, rfl⟩ := hw
  obtain rfl := he.unique _ hf hi
  rfl

theorem logFibre.of_ratio {i : Fin (𝒜).size} (hi : inFrame C (u₁) i)
    {V : C.prestable.curve.affineOpens} (hl : V.val ≤ 𝒪 i) (ht : ⊤ ≤ (u₁) ⁻¹ᵁ V.val)
    (m : (K C).over V.val ≅ SheafOfModules.unit (C.prestable.curve.ringCatSheaf.over V.val))
    (E : (Pbk (u₁)).obj (K C) ≅ unit k) (he : Omega.Reads m (u₁) E) {v : ℂ} :
    let d := inclusion C V (actualOpenFrameSections m le_rfl)
      (actualOpenFrameSections ((𝒜).frame i) hl)
    let c := actualMarkedOpenEvaluation (u₁) V.val ht d
    c ≠ 0 → atFibre C z B s E = c * v → logFibre C z B s i v := by
  intro d c hn hv
  obtain ⟨F, hf⟩ := Omega.exists_reads ((𝒜).frame i) (u₁) hi
  let f := (Pbk (u₁)).map ι₁
  have hd : Omega.scalarOf E F f = c :=
    congrArg (α).hom (he.image m _ hf ι₁ le_rfl hl ht)
  let _ : IsIso f := Omega.iso_of_ne E F f (hd ▸ hn)
  refine ⟨inferInstanceAs (IsIso f), F, hf, ?_⟩
  apply mul_left_cancel₀ hn
  rw [← hv, ← hd]
  exact (Omega.factor E F f (inFibre C z B s)).symm

end Vertical
end Fibre
end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
