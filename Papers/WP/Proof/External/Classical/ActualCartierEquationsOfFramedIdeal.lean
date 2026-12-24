import Papers.WP.Proof.External.Classical.ActualTwoLineCartierFlag

/-! The local regular equations follow from the given line identification of the ideal. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open WP.AlgebraicGeometry WP.AlgebraicGeometry.MarkedCurves
open WP.AlgebraicGeometry.AffineH1 WP.AlgebraicGeometry.ProjectiveH1
open WP.AlgebraicGeometry.CurveGenus WP.Geometry.SectionConormal
open WP.Geometry.ModuleHomSheaf WP.Geometry.ModuleHomSheaf.Pullback

namespace WP.NefFoundations

open NativeCuts


variable {K : Type} [Field K] {A : Type} [CommRing A] [Algebra ℝ A]
    {W : Scheme.{0}} {q : W ⟶ Spec (CommRingCat.of K)}

variable {T U : Scheme.{0}} (i : U ⟶ T) [IsClosedImmersion i]

local notation "ρ" => WP.Geometry.SectionConormal.evaluation i

/-- Trivialize the ideal, push its generator into the structural ring,
and identify its principal ideal with the actual kernel. -/
theorem cartierEquations_of_framedIdeal (L : T.Modules) {ι : Type} (O : ι → T.Opens)
    (hO : iSup O = ⊤) (ho : ∀ j, IsAffineOpen (O j))
    (F : ∀ j, L.over (O j) ≅ SheafOfModules.unit (T.ringCatSheaf.over (O j)))
    (d : L ≅ ideal i) : CartierEquations i := by
  intro x
  obtain ⟨j, hj⟩ := Opens.mem_iSup.mp (hO.symm ▸ Opens.mem_top x)
  let V := O j
  let e := (SheafOfModules.overFunctor T.ringCatSheaf V).mapIso d.symm ≪≫ F j
  let E := (actualOpenFrameSections e le_rfl).symm
  let r : Γ(T, V) := (inclusion i).app V (E 1)
  have hi : Function.Injective (Scheme.Modules.Hom.app (inclusion i) V) :=
    app_injective ((SheafOfModules.toSheaf T.ringCatSheaf).map (inclusion i)) V
  have mul (s : Γ(T, V)) : (inclusion i).app V (E s) = s * r := by
    have h : E s = s • E 1 := by rw [← E.map_smul, smul_eq_mul, mul_one]
    rw [h]
    exact ((inclusion i).val.app (op V)).hom.map_smul s (E 1)
  refine ⟨⟨V, ho j⟩, r, hj, ?_, ?_⟩
  · rw [Scheme.Hom.ker_apply]
    ext s
    change i.app V s = 0 ↔ s ∈ Ideal.span {r}
    rw [Ideal.mem_span_singleton]
    constructor
    · intro hs
      let S := ShortComplex.mk (inclusion i) ρ (inclusion_evaluation i)
      let _ := closed_evaluation_epi i
      have hh : S.ShortExact := { exact := ShortComplex.exact_kernel ρ }
      obtain ⟨z, hz⟩ := exists_kernel_section (schemeModuleUnderlyingAbComplex S)
        (shortExact_schemeModuleUnderlyingAb S hh) V s hs
      refine ⟨E.symm z, ?_⟩
      rw [mul_comm, ← mul, E.apply_symm_apply]
      exact hz.symm
    · rintro ⟨y, rfl⟩
      rw [mul_comm, ← mul]
      exact congrArg (fun k : ideal i ⟶ cutModule i => k.app V (E y)) (inclusion_evaluation i)
  · apply (mem_nonZeroDivisorsRight_iff _).mpr
    intro y hy
    apply E.injective
    apply hi
    rw [mul, hy, map_zero, map_zero]

end WP.NefFoundations
