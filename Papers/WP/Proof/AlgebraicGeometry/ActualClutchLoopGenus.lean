import Papers.WP.Proof.AlgebraicGeometry.ActualClutchLoopSectionAway
import Papers.WP.Proof.AlgebraicGeometry.ActualNodalConductorGenusFormula

/-! The single residue condition raises the actual arithmetic genus by one. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open WP.Geometry.Prestable WP.Geometry.SectionConormal WP.Geometry.SectionConormal.Comparison

namespace WP.AlgebraicGeometry.MarkedCurves.Clutch.Loop

variable {K : Type} [Field K] {X Y Z : Scheme.{0}} {g n : ℕ}
local notation "k" => Spec (CommRingCat.of K)
local notation "o" => IsLocalRing.closedPoint K
variable {B : Type} [CommRing B] [Algebra K B]
local notation:max "pt " A:max => Spec (CommRingCat.of A)
namespace Pinch

variable {q : X ⟶ pt K} {a b : pt K ⟶ X} (P : Pinch q a b)

local notation "D" => (P.f.equalizer P.l)
local notation "p" => Spec.algebraMap D P.ring
local notation "z" => actualPinchOriginResidue P.f P.l

open WP.AlgebraicGeometry.CurveGenus WP.AlgebraicGeometry.AffineH1 Opposite

open WP.AlgebraicGeometry.ProjectiveH1 WP.Geometry

private theorem finiteOfEquiv {V W : Type} [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] [Module.Finite K W] (e : V ≃ₗ[K] W) : Module.Finite K V :=
  Module.Finite.of_surjective e.symm.toLinearMap e.symm.surjective

private theorem pointH1 (b : pt K ⟶ pt K) : Subsingleton (nativeStructureCohomology b 1) := by
  let O := SheafOfModules.unit (pt K).ringCatSheaf
  let E : SheafOfModules.free (R := (pt K).ringCatSheaf) PUnit ≅ O :=
    coproductUniqueIso (fun _ : PUnit => O)
  let _ : O.IsQuasicoherent :=
    (SheafOfModules.isQuasicoherent (pt K).ringCatSheaf).prop_of_iso E inferInstance
  exact actualAffineModule_nativeH1_zero O

set_option maxHeartbeats 2400000 in
-- Compare the three Čech complexes with native structure cohomology in degrees zero and one.
theorem genus_eq [IsAlgClosed K] (h : PrestableFieldFibre q g) (ha : a ≫ q = 𝟙 _) :
    P.genus = g + 1 := by
  let _ := h.proper
  let _ := P.finite
  let _ := P.proper
  let _ : P.Y.IsSeparated := ⟨by rw [← terminal.comp_from P.d]; infer_instance⟩
  have H := P.prestable h ha
  have hX : PrestableFieldFibre (P.m ≫ P.d) g := by rw [P.over_base]; exact h
  have hb : P.base ≫ P.d = 𝟙 _ := by
    rw [base,← P.identify_first,Category.assoc,P.over_base,ha]
  let _ : IsClosedImmersion P.base := isClosedImmersion_of_comp_eq_id P.d _ hb
  let _ : IsProper (P.base ≫ P.d) := inferInstance
  let hc := actualProperReducedConnected_constants (P.base ≫ P.d) (𝟙 _)
    (by rw [hb,Category.id_comp])
  obtain ⟨m,U,hU,hA,hW⟩ := P.adapted
  have he (r) (s : Tuple m r) : sectionExact P.pull P.jump (sectionOpen U s) := by
    rcases hW r s with h₁|h₁
    · rw [h₁]; exact P.chart_exact
    exact P.away_exact (IsAffineOpen.iInf fun i => hA (s.val i)) h₁
  let S := ordered P.pull P.jump U he
  let hS := ordered_exact P.pull P.jump U he
  let Y₀ := (actualFiniteOrderedCechHomologyZeroEquivNativeStructure P.d U hU).trans
    (degreeZeroGroundEquiv P.d H.constants)
  let Y₁ := actualFiniteOrderedCechHomologyOneEquivNativeStructure P.d U hU hA
  let X₀ := (actualFiniteOrderedCechPushforwardHomologyZeroEquivNativeStructure P.d U hU P.m).trans
    (degreeZeroGroundEquiv _ hX.constants)
  let X₁ := actualFiniteOrderedCechPushforwardHomologyOneEquivNativeStructure P.m P.d U hU hA
  let T₀ := (actualFiniteOrderedCechPushforwardHomologyZeroEquivNativeStructure
    P.d U hU P.base).trans (degreeZeroGroundEquiv _ hc)
  let T₁ := actualFiniteOrderedCechPushforwardHomologyOneEquivNativeStructure P.base P.d U hU hA
  let _ := H.finiteH1
  let _ := hX.finiteH1
  let _ := pointH1 (P.base ≫ P.d)
  let _ : Module.Finite K (S.X₁.homology 0) := finiteOfEquiv Y₀
  let _ : Module.Finite K (S.X₂.homology 0) := finiteOfEquiv X₀
  let _ : Module.Finite K (S.X₃.homology 0) := finiteOfEquiv T₀
  let _ : Module.Finite K (S.X₁.homology 1) := finiteOfEquiv Y₁
  let _ : Module.Finite K (S.X₂.homology 1) := finiteOfEquiv X₁
  have euler := actualConductorCechEuler S hS T₁.injective.subsingleton
  have h₀ : Module.finrank K (S.X₁.homology 0) = 1 := Y₀.finrank_eq.trans (Module.finrank_self K)
  have h₁ : Module.finrank K (S.X₂.homology 0) = 1 := X₀.finrank_eq.trans (Module.finrank_self K)
  have h₂ : Module.finrank K (S.X₃.homology 0) = 1 := T₀.finrank_eq.trans (Module.finrank_self K)
  have h₃ : Module.finrank K (S.X₁.homology 1) = P.genus := Y₁.finrank_eq
  have h₄ : Module.finrank K (S.X₂.homology 1) = g := X₁.finrank_eq.trans hX.genus
  rw [h₀,h₁,h₂,h₃,h₄] at euler
  omega

theorem field_fibre [IsAlgClosed K] (h : PrestableFieldFibre q g) (ha : a ≫ q = 𝟙 _) :
    PrestableFieldFibre P.d (g + 1) := P.genus_eq h ha ▸ P.prestable h ha

end Pinch

end WP.AlgebraicGeometry.MarkedCurves.Clutch.Loop
