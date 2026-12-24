import Papers.WP.Proof.External.Classical.ActualIdealLocalNonunit
import Papers.WP.Proof.External.Classical.ActualPositiveTwistAddition

/-! Powers of the global section corresponding to an actual closed ideal. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open WP.AlgebraicGeometry WP.AlgebraicGeometry.MarkedCurves
open WP.AlgebraicGeometry.AffineH1 WP.AlgebraicGeometry.ProjectiveH1
open WP.AlgebraicGeometry.CurveGenus WP.Geometry.SectionConormal
open WP.Geometry.ModuleHomSheaf WP.Geometry.ModuleHomSheaf.Pullback

namespace WP.NefFoundations.NativeCuts

open WP.Geometry.ModuleHomSheaf.LineFrame

variable {X Y : Scheme.{0}} (L : X.Modules) {ι : Type} (O : ι → X.Opens)
    (F : ∀ i, L.over (O i) ≅ SheafOfModules.unit (X.ringCatSheaf.over (O i)))

local notation "P" => columnPower L O F
local notation "E" => actualFramedLinePower_overFrame L O F

private abbrev res {U V : X.Opens} (h : V ≤ U) := openCoefficientRestriction (X := X) h

private theorem coeff_restriction {W : X.Opens} {i : ι} (h : W ≤ O i) (d : ℕ)
    (z : Γ(P d, ⊤)) :
    actualOpenFrameSections (E d i) h
      ((P d).presheaf.map (homOfLE (show W ≤ ⊤ from le_top)).op z) =
        res (le_inf le_top h) (z.val i) := by
  change res (le_inf le_rfl h) (res (inf_le_inf_right (O i) le_top) (z.val i)) = _
  rw [← RingHom.comp_apply, ← openCoefficientRestriction_trans]

/-- Given a degree-one section, all powers are actual maps with
the corresponding power coefficient on the chosen frame. -/
theorem exists_power_ideal_sections {W : X.Opens} {i : ι} (h : W ≤ O i)
    (z : Γ(P 1, ⊤)) (c : Γ(X, W))
    (hc : actualOpenFrameSections (E 1 i) h
      ((P 1).presheaf.map (homOfLE (show W ≤ ⊤ from le_top)).op z) = c) :
    ∃ s : ∀ d, unit X ⟶ P d, ∀ d, actualOpenFrameSections (E d i) h
      (Scheme.Modules.Hom.app (s d) W (1 : Γ(X, W))) = c ^ d := by
  let v (d : ℕ) : Γ(P d, ⊤) := ⟨fun k => z.val k ^ d, by
    intro k l
    simpa only [map_pow, pow_one, mul_pow] using congrArg (· ^ d) (z.property k l)⟩
  let s (d : ℕ) := (actualGlobalUnitSectionEquiv (P d)).symm (v d)
  refine ⟨s, fun d => ?_⟩
  have hs : Scheme.Modules.Hom.app (s d) ⊤ (1 : Γ(X, ⊤)) = v d :=
    (actualGlobalUnitSectionEquiv (P d)).apply_symm_apply _
  let f := (homOfLE (show W ≤ (⊤ : X.Opens) from le_top)).op
  have hn := PresheafOfModules.naturality_apply (s d).val f (1 : Γ(X, ⊤))
  change Scheme.Modules.Hom.app (s d) W (X.presheaf.map f 1) =
    (P d).presheaf.map f (Scheme.Modules.Hom.app (s d) ⊤ (1 : Γ(X, ⊤))) at hn
  rw [map_one, hs] at hn
  rw [hn, coeff_restriction, ← hc, coeff_restriction]
  exact map_pow (res (show W ≤ (⊤ : X.Opens) ⊓ O i from le_inf le_top h)) (z.val i) d

private theorem comparison_coefficient {D B : X.Modules} (θ : D ≅ B)
    {V W : X.Opens} (h : W ≤ V)
    (e : B.over V ≅ SheafOfModules.unit (X.ringCatSheaf.over V)) (x : Γ(D, W)) :
    actualOpenFrameSections e h (Scheme.Modules.Hom.app θ.hom W x) =
      actualOpenFrameSections ((SheafOfModules.overFunctor X.ringCatSheaf W).mapIso θ ≪≫
        actualOpenFrame_restrict h e) le_rfl x := rfl

private theorem exists_nonunit_section {D B : X.Modules} [IsIntegral X] [IsIntegral Y]
    (a : Y ⟶ X) (d : D ≅ ideal a) (θ : homSheaf X D (unit X) ≅ B)
    {W V : X.Opens} [Nonempty W] [Nonempty (a ⁻¹ᵁ W)] (h : W ≤ V)
    (u : D.over W ≅ SheafOfModules.unit (X.ringCatSheaf.over W))
    (e : B.over V ≅ SheafOfModules.unit (X.ringCatSheaf.over V)) :
    ∃ (c : Γ(X, W)) (z : Γ(B, ⊤)), c ≠ 0 ∧ ¬ IsUnit c ∧
      actualOpenFrameSections e h
        (B.presheaf.map (homOfLE (show W ≤ ⊤ from le_top)).op z) = c := by
  let f := d.hom ≫ inclusion a
  let r := (SheafOfModules.overFunctor X.ringCatSheaf W).mapIso θ ≪≫
    actualOpenFrame_restrict h e
  let R := actualOpenFrameSections r le_rfl
  have hR := ideal_coefficient_nonunit a d W u R
  let z := Scheme.Modules.Hom.app θ.hom ⊤ (f.over ⊤)
  refine ⟨R (f.over W), z, hR.1, hR.2, ?_⟩
  let k := (homOfLE (show W ≤ (⊤ : X.Opens) from le_top)).op
  have hn := PresheafOfModules.naturality_apply θ.hom.val k (f.over ⊤)
  change Scheme.Modules.Hom.app θ.hom W (restrict X D (unit X) le_top (f.over ⊤)) =
    B.presheaf.map k z at hn
  rw [restrict_over] at hn
  rw [← hn]
  exact comparison_coefficient θ h e (f.over W)

/-- A frame meeting the actual divisor supplies the required coefficient
and every power section directly from the dual ideal identification. -/
theorem ideal_power_sections [IsIntegral X] [IsIntegral Y]
    (hO : iSup O = ⊤) (a : Y ⟶ X) (d : lineDual (P 1) ≅ ideal a)
    {W : X.Opens} {i : ι} [Nonempty W] [Nonempty (a ⁻¹ᵁ W)] (h : W ≤ O i) :
    ∃ (c : Γ(X, W)) (s : ∀ k, unit X ⟶ P k), c ≠ 0 ∧ ¬ IsUnit c ∧
      ∀ k, actualOpenFrameSections (E k i) h
        (Scheme.Modules.Hom.app (s k) W (1 : Γ(X, W))) = c ^ k := by
  let u := actualOpenFrame_restrict h (lineDualFrame (P 1) O (E 1) i)
  obtain ⟨c, z, hc, hn, hz⟩ := exists_nonunit_section a d
    (lineTwist_unit L O F hO 1) h u (E 1 i)
  obtain ⟨s, hs⟩ := exists_power_ideal_sections L O F h z c hz
  exact ⟨c, s, hc, hn, hs⟩

end WP.NefFoundations.NativeCuts
