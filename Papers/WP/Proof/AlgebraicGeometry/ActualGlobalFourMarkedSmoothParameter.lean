import Papers.WP.Proof.AlgebraicGeometry.ActualGlobalFourMarkedAffineParameter

/-! Classification of smooth geometric four-pointed curves by the actual parameter. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open WP.Geometry.ComponentStability WP.Geometry.Prestable WP.Geometry.NonzeroProjectiveLine
open WP.Geometry.ProjectiveNodeComponents WP.Geometry.ProjectiveLineSpecialPoints
open WP.Geometry WP.Geometry.GlobalBoundary WP.Geometry.GlobalFourMarked
open WP.Geometry.ThreePatchBase
open scoped WP.Geometry.ThreePatchBase

namespace WP.AlgebraicGeometry.MarkedCurves.FourChart

local notation "model" => globalFourMarkedStableFamily ℂ
local notation "axis" => lineStructureMorphism ℂ

variable {K : Type} [Field K]

variable {X : Scheme.{0}} {q : X ⟶ Spec (CommRingCat.of K)}
    {s : Fin 4 → (Spec (CommRingCat.of K) ⟶ X)}

private theorem normalize (j : X ≅ projectiveLine K) (hj : j.hom ≫ lineStructureMorphism K = q)
    (hs : ∀ i, s i ≫ q = 𝟙 _) (hi : Function.Injective s) :
    ∃ (e : X ≅ projectiveLine K) (a : K), e.hom ≫ lineStructureMorphism K = q ∧
      a ≠ 0 ∧ a ≠ 1 ∧ s 0 ≫ e.hom = affinePoint K 0 ∧ s 1 ≫ e.hom = infinityPoint K ∧
      s 2 ≫ e.hom = affinePoint K a ∧ s 3 ≫ e.hom = affinePoint K 1 := by
  let k : Fin 3 → Fin 4 := ![0, 3, 1]
  have hk : Function.Injective k := by decide
  let t (i : Fin 3) := s (k i) ≫ j.hom
  have ht (i : Fin 3) : t i ≫ lineStructureMorphism K = 𝟙 _ := by
    unfold t
    rw [Category.assoc, hj, hs]
  have hin : Function.Injective t := fun _ _ h => hk (hi ((cancel_mono j.hom).mp h))
  obtain ⟨d, ⟨hd, hm⟩, _⟩ := original_projectiveLine_three_point_normalization K t ht hin
  let e := j ≪≫ d
  have he : e.hom ≫ lineStructureMorphism K = q := by
    unfold e
    rw [Iso.trans_hom, Category.assoc, hd, hj]
  have h₀ : s 0 ≫ e.hom = affinePoint K 0 := (Category.assoc _ _ _).symm.trans (hm 0)
  have h₁ : s 1 ≫ e.hom = infinityPoint K := (Category.assoc _ _ _).symm.trans (hm 2)
  have h₃ : s 3 ≫ e.hom = affinePoint K 1 := (Category.assoc _ _ _).symm.trans (hm 1)
  have hx : (s 2 ≫ e.hom) ≫ lineStructureMorphism K = 𝟙 _ := by rw [Category.assoc, he, hs]
  have hn {i : Fin 4} (h : (2 : Fin 4) ≠ i) : s 2 ≫ e.hom ≠ s i ≫ e.hom :=
    fun e' => h (hi ((cancel_mono e.hom).mp e'))
  rcases fieldPoint_eq_affine_or_infinity K _ hx with ⟨a, ha⟩ | ha
  · refine ⟨e, a, he, ?_, ?_, h₀, h₁, ha, h₃⟩
    · rintro rfl
      exact hn (i := 0) (by decide) (ha.trans h₀.symm)
    rintro rfl
    exact hn (i := 3) (by decide) (ha.trans h₃.symm)
  exact False.elim (hn (i := 1) (by decide) (ha.trans h₁.symm))

/-- Over any geometric point of any complex scheme, the original affine patch
already supplies the ordered comparison when the fibre is irreducible. -/
theorem irreducible [IsAlgClosed K] [IsReduced X] [IrreducibleSpace ↥X]
    (h : PrestableFieldFibre q 0) (hs : ∀ i, s i ≫ q = 𝟙 _) (hi : Function.Injective s)
    (σ : ℂ →+* K) :
    ∃ z : Spec (CommRingCat.of K) ⟶ projectiveLine ℂ,
      z ≫ axis = Spec.map (CommRingCat.ofHom σ) ∧
        Nonempty (MarkedFamilyIso q (pullback.snd (model).prestable.projection z)
          s (fibreMarks (model).prestable z)) := by
  have hX : (Set.univ : Set X) ∈ irreducibleComponents ↥X := by
    rw [irreducibleComponents_eq_singleton]
    exact Set.mem_singleton _
  obtain ⟨i, hc, ho, hr⟩ := actualGenusZero_closedComponent_exists_line q h _ hX
  let : Surjective i := ⟨Set.range_eq_univ.mp hr⟩
  let : IsIso i := isIso_of_isClosedImmersion_of_surjective i
  let j := (asIso i).symm
  have hj : j.hom ≫ lineStructureMorphism K = q := by
    rw [← ho]
    exact IsIso.inv_hom_id_assoc i _
  obtain ⟨e, a, he, h₀, h₁, ha, hb, hc', hd⟩ := normalize j hj hs hi
  let : Algebra ℂ K := σ.toAlgebra
  let ρ := (Polynomial.aeval (R := ℂ) a⁻¹).toRingHom
  have hv : GeneralFieldFibre.scalarValue ℂ K ρ = a⁻¹ := Polynomial.aeval_X _
  have h₀' : GeneralFieldFibre.scalarValue ℂ K ρ ≠ 0 := hv.symm ▸ inv_ne_zero h₀
  have h₁' : GeneralFieldFibre.scalarValue ℂ K ρ ≠ 1 := by rw [hv]; exact inv_ne_one.mpr h₁
  let d := GeneralFibreGlobal.nonzeroFibreIso ℂ K ρ h₀'
  have hm (l : Fin 4) : s l ≫ e.hom ≫ d.inv = GeneralMarkedFibre.fieldMark ℂ K ρ l := by
    rw [← Category.assoc]
    fin_cases l
    · exact (congrArg (fun z => z ≫ d.inv) ha).trans
        (MarkedFibreRigidity.zero_coordinate _ _ _ h₀')
    · exact (congrArg (fun z => z ≫ d.inv) hb).trans
        (MarkedFibreRigidity.infinity_coordinate _ _ _ h₀')
    · have h' := OriginalMarkedCartier.field_fourth_coordinate K ℂ ρ h₀'
      rw [hv, inv_inv] at h'
      exact (congrArg (fun z => z ≫ d.inv) hc').trans h'
    exact (congrArg (fun z => z ≫ d.inv) hd).trans
      (MarkedFibreRigidity.one_coordinate _ _ _ h₀')
  have hd' : d.inv ≫ GeneralFieldFibre.structureMorphism ℂ K ρ = lineStructureMorphism K :=
    GeneralFibreGlobal.nonzeroFibreIso_inv_ground _ _ _ _
  let m : MarkedFamilyIso q (GeneralFieldFibre.structureMorphism ℂ K ρ) s
      (GeneralMarkedFibre.fieldMark ℂ K ρ) :=
    ⟨e ≪≫ d.symm, by rw [Iso.trans_hom, Iso.symm_hom, Category.assoc, hd', he], hm⟩
  exact ⟨point ρ h₁', point_ground ρ h₁' σ (fun x => Polynomial.aeval_C _ _),
    ⟨m.trans (affineComparison ρ h₁').symm⟩⟩

end WP.AlgebraicGeometry.MarkedCurves.FourChart
