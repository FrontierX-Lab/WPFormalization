import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneRegularGraph
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetFreshLog

/-! Canonical scalar and logarithmic reading for a smooth fibre in an arbitrary family. -/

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

def fibreIso :
    (Pbk B.x).obj (conormal (mark hr B.A)) ≅ (Pbk (u₁)).obj (K C) := by
  let _ := separated C
  let _ : IsIso (conormalMap (mark hr B.A) B.point B.previous B.x B.marked_square.w) :=
    previous_iso B
  exact asIso (conormalMap (mark hr B.A) B.point B.previous B.x B.marked_square.w) ≪≫
    movingFibre C z B.point B.section_eq

def inFibre : (Pbk (u₁)).obj (K C) ⟶ unit k :=
  Omega.value (change hr s) (fibreIso C z B)

def atFibre (E : (Pbk (u₁)).obj (K C) ≅ unit k) : ℂ :=
  (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom (unitCoefficient (E.inv ≫ inFibre C z B s))

open Deligne.MarkTest Deligne.Split.Vanishing
local notation "L₁" => actualStableCanonicalLogarithmicLine_arbitraryBase C
local notation "ι₁" => actualStableMarkedLogarithmicTwist_inclusion C (K C)
local notation "𝒜" => actualStableLogarithmicFiniteFrames_arbitraryBase C
local notation "𝒪" => charts C
local notation "α" => Scheme.ΓSpecIso (CommRingCat.of ℂ)

def logFibre (i : Fin (𝒜).size) (v : ℂ) : Prop :=
  ∃ (h : IsIso ((Pbk (u₁)).map ι₁)) (E : (Pbk (u₁)).obj L₁ ≅ unit k),
    letI := h
    Omega.Reads ((𝒜).frame i) (u₁) E ∧
      v = atFibre C z B s (asIso ((Pbk (u₁)).map ι₁) ≪≫ E)

theorem logFibre.turn_value {i j : Fin (𝒜).size} {v : ℂ}
    (h : logFibre C z B s i v)
    (hi : inFrame C (u₁) i) (hj : inFrame C (u₁) j) :
    logFibre C z B s j (turn C i j (u₁) * v) := by
  obtain ⟨hI, E, hE, rfl⟩ := h
  obtain ⟨F, hF⟩ := Omega.exists_reads ((𝒜).frame j) (u₁) hj
  refine ⟨hI, F, hF, ?_⟩
  have ht := Omega.transition_value (𝒪) (𝒜).frame hE hF (hi.both hj)
  rw [turn, Patch.reading_eq _ (hi.both hj)]
  change (α).hom _ = actualMarkedOpenEvaluation _ _ (hi.both hj) _ at ht
  rw [← ht, atFibre, atFibre, ← map_mul (α).hom.hom, ← unitCoefficient_comp]
  simp only [Iso.trans_inv, Category.assoc, Iso.hom_inv_id_assoc]

theorem atFibre_eq [Smooth C.prestable.projection]
    (E : (Pbk (u₁)).obj (K C) ≅ unit k) : atFibre C z B s E = atFamily C z B s E := rfl

theorem logFibre_iff [Smooth C.prestable.projection] (i : Fin (𝒜).size) (v : ℂ) :
    logFibre C z B s i v ↔ logNumber C z B s i v := Iff.rfl

end Vertical
end Fibre
end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
