import Papers.WP.Proof.External.Classical.ActualTwoTermRestrictionBounds

/-! On a fixed positive twist, negative saturation only needs its finite sections. -/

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

variable {K : Type} [Field K] {T : Scheme.{0}} {q : T ⟶ Spec (CommRingCat.of K)}
    {A B C : T.Modules}

local notation "H" => actualNativeAffineModuleCohomology q

theorem LowFinite.transfer (h : LowFinite q A) (e : A ≅ B) : LowFinite q B := by
  let _ := structureHasExt T
  let f := (SheafOfModules.toSheaf T.ringCatSheaf).mapIso e
  have hi (i : ℕ) : Function.Injective (nativeMap q e.inv i) := by
    apply Function.LeftInverse.injective (g := nativeMap q e.hom i)
    intro x
    change Sheaf.H.map f.hom i (Sheaf.H.map f.inv i x) = x
    rw [← Sheaf.H.map_comp_apply, f.inv_hom_id, Sheaf.H.map_id_apply]
  let _ := h.fin₀
  let _ := h.fin₁
  exact ⟨Module.Finite.of_injective _ (hi 0), Module.Finite.of_injective _ (hi 1)⟩

variable (L M : T.Modules) {ι κ : Type} (O : ι → T.Opens) (P : κ → T.Opens)
    (F : ∀ i, L.over (O i) ≅ SheafOfModules.unit (T.ringCatSheaf.over (O i)))
    (G : ∀ j, M.over (P j) ≅ SheafOfModules.unit (T.ringCatSheaf.over (P j)))

local notation "S" => twistGrid L M O P F G

variable [IsIntegral T] [IsNoetherian T] [T.IsSeparated]
    (hO : iSup O = ⊤) (hP : iSup P = ⊤)
    (ho : ∀ i, IsAffineOpen (O i)) (hp : ∀ j, IsAffineOpen (P j))
    {U V : Scheme.{0}} [IsIntegral U] [IsNoetherian U]
    [IrreducibleSpace ↥V] [NoetherianSpace ↥V]
    (a : U ⟶ T) [IsClosedImmersion a] (b : V ⟶ T) [IsClosedImmersion b]
    (da : topologicalKrullDim U ≤ 1) (db : topologicalKrullDim V ≤ 1)

local notation "D" => columnPower L O F 1

omit [AlgebraicGeometry.IsNoetherian U] [IsClosedImmersion a] in
include hO hP ho hp in
/-- A nonempty integral divisor replaces any rational zero assumption.
All powered sections in the saturation argument come from its actual ideal. -/
theorem grid_vanish_of_low (ha : lineDual D ≅ ideal a)
    (i j : ℕ) (hS : LowFinite q (S 0 j)) :
    ∃ k, i ≤ k ∧ Subsingleton (actualNativeAffineModuleCohomology q (S k j) 0) := by
  obtain ⟨y⟩ := (inferInstance : Nonempty U)
  obtain ⟨r, hr⟩ := Opens.mem_iSup.mp (hO.symm ▸ Opens.mem_top (a y))
  obtain ⟨l, hl⟩ := Opens.mem_iSup.mp (hP.symm ▸ Opens.mem_top (a y))
  let W := O r ⊓ P l
  let _ : Nonempty W := ⟨⟨a y, hr, hl⟩⟩
  let _ : Nonempty (a ⁻¹ᵁ W) := ⟨⟨y, hr, hl⟩⟩
  obtain ⟨c, s, hc, hn, hs⟩ := ideal_power_sections L O F hO a ha
    (show W ≤ O r from inf_le_left)
  let C (k : ι × κ) := O k.1 ⊓ P k.2
  have hC : iSup C = ⊤ := by
    apply top_unique
    intro x _
    obtain ⟨u, hu⟩ := Opens.mem_iSup.mp (hO.symm ▸ Opens.mem_top x)
    obtain ⟨v, hv⟩ := Opens.mem_iSup.mp (hP.symm ▸ Opens.mem_top x)
    exact Opens.mem_iSup.mpr ⟨(u, v), hu, hv⟩
  let f := actualFramedLinePower_overFrame L O F
  let g := actualFramedLinePower_overFrame M P G j
  let _ := (hS.transfer (unitSourceIso T (columnPower_zero L O F hO)
    (columnPower M P G j))).fin₀
  let _ := Module.Finite.equiv (nativeSections q (columnPower M P G j))
  obtain ⟨m, hm⟩ := exists_actualFramedLineHomPowerSaturation q W ((ho r).inf (hp l))
    (columnPower L O F) (columnPower M P G j)
    (actualOpenFrame_restrict (show W ≤ P l from inf_le_right) (g l))
    (fun d => actualOpenFrame_restrict (show W ≤ O r from inf_le_left) (f d r))
    c hc hn s hs C hC
    (fun k => (actualOpenFrame_pullbackIso (actualOpenFrame_restrict
      (show C k ≤ P k.2 from inf_le_right) (g k.2))).symm)
    (fun d k => (actualOpenFrame_pullbackIso (actualOpenFrame_restrict
      (show C k ≤ O k.1 from inf_le_left) (f d k.1))).symm)
  let _ := hm (max i m) (le_max_right _ _)
  exact ⟨max i m, le_max_left _ _, (nativeHomZeroEquiv q
    (columnPower L O F (max i m)) (columnPower M P G j)).injective.subsingleton⟩

end WP.NefFoundations.NativeCuts
