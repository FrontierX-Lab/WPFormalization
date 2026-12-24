import Papers.WP.Proof.AlgebraicGeometry.ActualDelignePointComponent

/-! Choose a nonzero logarithmic section on the actual normalization.
On rational components prescribe its zero at the chosen point. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open WP.Geometry.GroundSections WP.AlgebraicGeometry.CurveGenus
open scoped DirectSum

namespace WP.AlgebraicGeometry.MarkedCurves.Deligne.Split

local notation:max "pt " K:max => Spec (CommRingCat.of K)

open ArbitraryLogarithmic WP.Geometry.Prestable

variable {K : Type} [Field K] {g n k d e r : ℕ}
    (F : StableMarkedCurveFamily (pt K) g n)
local notation "A" => actualStableLogarithmicFiniteFrames_arbitraryBase F
local notation "q" => F.prestable.projection
local notation "X" => F.prestable.curve

local notation "nv" => actualZariskiLinePowerSections_nonvanishing (opens F) (units F)
local notation "O" => opens F
local notation "U" => units F
local notation "W₀" => W (opens F)
local notation "res" => openCoefficientRestriction

variable (p : pt K ⟶ F.prestable.curve) {m : ℕ} {V T : F.prestable.curve.Opens}
    {i j : Fin (actualStableLogarithmicFiniteFrames_arbitraryBase F).size}

variable (a : pointed F p (r + 1) ⟶ power F 1)



variable [IsAlgClosed K]

theorem finite_aut :
    Finite (MarkedFamilyIso q q F.prestable.marks F.prestable.marks) := by
  let Q := pullback.snd q (𝟙 (pt K))
  let P := pullback.fst q (𝟙 (pt K))
  let t := fibreMarks F.prestable (𝟙 (pt K))
  have hp : P ≫ q = Q := by rw [show P = pullback.fst q (𝟙 _) from rfl,
    pullback.condition,Category.comp_id]
  let b : MarkedFamilyIso q Q F.prestable.marks t := {
    iso := (asIso P).symm
    hom_over := by
      change inv P ≫ Q = q
      rw [← hp, IsIso.inv_hom_id_assoc]
    marks i := by
      apply (cancel_mono P).mp
      change ((F.prestable.marks i) ≫ inv P) ≫ P = t i ≫ P
      simp [t,fibreMarks,P] }
  let _ : Finite (MarkedFamilyIso Q Q t t) := F.stable K (𝟙 (pt K))
  refine Finite.of_injective (fun u => b.symm.trans (u.trans b)) ?_
  intro u z h
  apply MarkedFamilyIso.ext_iso
  apply Iso.ext
  have he := congrArg (fun m : MarkedFamilyIso Q Q t t => m.iso.hom) h
  change b.iso.inv ≫ (u.iso.hom ≫ b.iso.hom) = b.iso.inv ≫ (z.iso.hom ≫ b.iso.hom) at he
  exact (cancel_mono b.iso.hom).mp ((cancel_epi b.iso.inv).mp he)

variable [IsReduced F.prestable.curve] [IsNoetherian F.prestable.curve]
    [CharZero K] [IsProper F.prestable.projection]
    (w : Fin (m + 1) ≃ IrreducibleComponent F.prestable.curve) (l : Fin (m + 1))

local notation "o" => IsLocalRing.closedPoint K
local notation "N" => actualIntegralSchemeNormalization (actualReducedCurveComponent (w l))
local notation "ι" => actualReducedCurveComponentι (w l)
local notation "ν" => actualIntegralSchemeNormalizationMap (actualReducedCurveComponent (w l))
local notation "v" => componentMap F w l
local notation "π" => componentProjection F w l
local notation "Z" => actualZariskiLinePowerSections_nonvanishing (charts F v)
  (actualZariskiGluedLine_restrictTransition (opens F) (units F) v)

open WP.Geometry.ModuleHomSheaf WP.Geometry.SectionConormal

set_option maxRecDepth 3400 in
set_option maxHeartbeats 3000000 in
-- The normalized component comparison uses both the chosen atlas and the Cartier twist.
theorem component_section (hr : 2 < 2 * g + n) (hr' : 0 < r) (y : pt K ⟶ N)
    (hy : y ≫ π = 𝟙 _) :
    ∃ z : Along F v r, (Z z : Set N).Nonempty ∧
      (y o ∉ Z z ∨ ¬ Subsingleton (nativeStructureCohomology π 1)) := by
  let _ : Nonempty ↥(X) := ⟨(v) (y o)⟩
  let _ := actualFieldScheme_connected_of_groundConstants_surjective q
    (stable_fibre F).constants.surjective
  let _ := finite_aut F
  let hN := actualStableGeometricFamily_atWorstNodal F
  let _ := actualNormalizedComponent_isSeparated q w l hN
  let E := actualNormalizedComponentCanonicalModuleFrame q w l hN
  let u := F.prestable.marks
  let d := actualNormalizedComponentSpecialDivisorι q w u l F.prestable.section_eq
  let M := homSheaf (N) (ideal d) (actualCanonicalModuleAtlasLine E)
  let e : (Scheme.Modules.pullback (v)).obj
      (actualStableCanonicalLogarithmicLine_arbitraryBase F) ≅ M := by
    unfold componentMap
    rw [← actualNormalizationComponentι_comp_normalization q w l]
    exact actualStableNormalizedLogarithmicSpecialDivisorComparison_of_original F w l
  let P := actualNormalizedComponentPrestableFieldFibre q w l hN
  let _ : IsProper π := P.proper
  let _ : IsLocallyNoetherian N := LocallyOfFiniteType.isLocallyNoetherian (π)
  let _ : CompactSpace ↥(N) := QuasiCompact.compactSpace_of_compactSpace (π)
  let _ : IsNoetherian N := ⟨⟩
  have hd := (stable_fibre F).dimension.le
  have he : Module.finrank K (nativeStructureCohomology q 1) = g := (stable_fibre F).genus
  by_cases h : Subsingleton (nativeStructureCohomology π 1)
  · obtain ⟨t,ht,hz⟩ := exists_actualStableGenusZeroNormalizedLogarithmicSection_zeroAtRationalPoint
      q w u l F.prestable.section_eq hN hd hr he (Module.finrank_zero_iff.mpr h) y hy
    obtain ⟨z,hn,hz'⟩ := section_with_zero F v hr' e y t ht hz
    exact ⟨z,hn,Or.inl hz'⟩
  · obtain ⟨t⟩ := exists_actualStableNormalizedLogarithmicSection_withRationalZero
      q w u l F.prestable.section_eq hN hd hr he
    obtain ⟨z,hn,_⟩ := section_with_zero F v hr' e t.point t.value
      t.value_ne_zero t.value_pullback_zero
    exact ⟨z,hn,Or.inr h⟩

end WP.AlgebraicGeometry.MarkedCurves.Deligne.Split
