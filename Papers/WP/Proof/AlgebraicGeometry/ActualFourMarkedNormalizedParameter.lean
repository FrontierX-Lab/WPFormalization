import Papers.WP.Proof.AlgebraicGeometry.ActualSmoothFourMarkedOpen
import Papers.WP.Proof.Geometry.RelativeProjectiveLineGlobalMarkRigidity

/-! Normalize three sections of an irreducible family and read off its fourth point. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open WP.Geometry.ComponentStability WP.Geometry.Prestable WP.Geometry.NonzeroProjectiveLine
open WP.Geometry.ProjectiveNodeComponents WP.Geometry.ProjectiveLineSpecialPoints
open WP.Geometry WP.Geometry.ThreePatchBase WP.AlgebraicGeometry.MarkedCurves
open scoped WP.Geometry.ThreePatchBase WP.Geometry.NonzeroProjectiveLine
open WP.Geometry.SmoothBaseP1

namespace WP.AlgebraicGeometry.MarkedCurves.FourChart

local notation "model" => globalFourMarkedStableFamily ℂ
local notation "axis" => lineStructureMorphism ℂ
local notation "inclusion" => openPatch ℂ 0
local notation "base" => inclusion ≫ axis
local notation "R₀" => BaseRing ℂ
local notation "ρ₀" => parameterMap ℂ
local notation "U₀" => Spec (CommRingCat.of R₀)
local notation "g₀" => RelativeP1.basePoint ℂ R₀ ρ₀
local notation "a₀" => Spec.map (CommRingCat.ofHom ρ₀)

variable {T : Scheme.{0}}

variable (p : T ⟶ Spec (CommRingCat.of ℂ)) (F : StableMarkedCurveFamily T 0 4)
local notation "r" => F.prestable.projection
local notation "σ" => F.prestable.marks

/-- The three labels that become 0,1,∞ in the smooth trivialization. -/
def trinionLabels : Fin 3 ↪ Fin 4 := ⟨![1, 3, 0], by decide⟩

private theorem special_section (i : Fin 3) : specialPoint ℂ i ≫ axis = 𝟙 _ := by
  let a := RelativeP1.originalRelativeMark ℂ (𝟙 (Spec (CommRingCat.of ℂ))) i
  have h := congrArg (fun m => a ≫ m)
    (pullback.condition (f := axis) (g := 𝟙 (Spec (CommRingCat.of ℂ))))
  simpa only [a, ← Category.assoc, RelativeP1.originalRelativeMark_fst,
    RelativeP1.originalRelativeMark_ground, Category.id_comp] using h

private theorem avoid_fixed (j : Fin 3 ↪ Fin 4) (k : Fin 4) (hk : ∀ i, j i ≠ k)
    (a : F.prestable.curve ⟶ projectiveLine ℂ) (ha : IsPullback a r axis p)
    (hm : ∀ i, σ (j i) ≫ a = p ≫ specialPoint ℂ i)
    (x : T) (i : Fin 3) : (σ k ≫ a) x ∉ Set.range (specialPoint ℂ i) := by
  intro h
  have h' : IsPullback (σ (j i) ≫ r) p p (specialPoint ℂ i ≫ axis) := by
    rw [F.prestable.section_eq, special_section]
    exact IsPullback.id_horiz p
  have hs : Set.range (σ (j i)) = a ⁻¹' Set.range (specialPoint ℂ i) := by
    simpa only [Set.preimage_univ, Set.image_univ] using
      Scheme.image_preimage_eq_of_isPullback (h'.of_right (hm i) ha.flip).flip
        (Set.univ : Set (Spec (CommRingCat.of ℂ)))
  have ht : σ k x ∈ Set.range (σ (j i)) := by
    rw [hs]
    exact h
  exact (Set.disjoint_left.mp (F.prestable.disjoint (hk i))) ht (Set.mem_range_self _)

/-- Arbitrary irreducible families, even over nonreduced bases, carry a
canonical parameter once their first three labels are fixed. -/
theorem normalized_parameter (hF : ActualMarkedIrreducibleFibres F)
    (π : Equiv.Perm (Fin 4)) :
    ∃ (u : T ⟶ U₀) (a : F.prestable.curve ⟶ projectiveLine ℂ),
      u ≫ g₀ = p ∧ IsPullback a r axis p ∧
      (∀ i, σ (π.symm (trinionLabels i)) ≫ a = p ≫ specialPoint ℂ i) ∧
      σ (π.symm 2) ≫ a = u ≫ commonToLine ℂ := by
  let j := trinionLabels.trans π.symm.toEmbedding
  let k := π.symm 2
  have hk (i : Fin 3) : j i ≠ k :=
    fun h => (show trinionLabels i ≠ 2 by fin_cases i <;> decide) (π.symm.injective h)
  let G := actualStableSelectedMarks j F (actualSelectedThreeStable p j F hF)
  obtain ⟨e⟩ := exists_actualStableTrinionMarkedIso p G
  let a := e.iso.hom ≫ pullback.fst axis p
  have hg : a ≫ axis = r ≫ p := by
    unfold a
    rw [Category.assoc, pullback.condition, ← Category.assoc, e.hom_over]
    rfl
  have ha : IsPullback a r axis p := IsPullback.of_iso_pullback ⟨hg⟩ e.iso rfl e.hom_over
  have hm (i : Fin 3) : σ (j i) ≫ a = p ≫ specialPoint ℂ i := by
    change G.prestable.marks i ≫ e.iso.hom ≫ pullback.fst axis p = _
    rw [← Category.assoc, e.marks, RelativeP1.originalRelativeMark_fst]
  obtain ⟨u, hu⟩ := common_factor _ (avoid_fixed p F j k hk a ha hm)
  refine ⟨u, a, ?_, ha, hm, hu.symm⟩
  have hc : commonToLine ℂ ≫ axis = g₀ := by
    rw [commonToLine, Category.assoc, linePolynomialChart_ground, ← Spec.map_comp]
    rfl
  rw [← hc, ← Category.assoc, hu, Category.assoc, hg, ← Category.assoc,
    F.prestable.section_eq, Category.id_comp]

end WP.AlgebraicGeometry.MarkedCurves.FourChart
