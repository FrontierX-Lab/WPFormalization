import Papers.WP.Proof.AlgebraicGeometry.ActualOnePointWeierstrassSchemeDenseChart
import Papers.WP.Proof.AlgebraicGeometry.ActualOnePointWeierstrassMarkedComplement
import Papers.WP.Proof.AlgebraicGeometry.MarkedStableFamilies

/-! Isomorphisms of marked short cubics restrict to the actual affine algebras. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory
open scoped WP.AlgebraicGeometry.MarkedCurves.WeierstrassProjective

namespace WP.AlgebraicGeometry.MarkedCurves.WeierstrassProjective

variable (K : Type) [CommRing K] (A B C D : K)

local instance affineRestriction_intoCurve_isOpenImmersion (a b : K) (i : Fin 3) :
    IsOpenImmersion (intoCurve K a b i) := by
  unfold intoCurve
  infer_instance

private theorem affineRestriction_intoCurve_opensRange (a b : K) (i : Fin 3) :
    (intoCurve K a b i).opensRange = chartOpen K a b i :=
  Proj.opensRange_awayι (grading K a b) (variableClass K a b i)
    (variableClass_degree_one K a b i) Nat.zero_lt_one

abbrev MarkedCubicIso :=
  MarkedFamilyIso (toBase K A B) (toBase K C D)
    (fun _ : Fin 1 => mark K A B) (fun _ : Fin 1 => mark K C D)

private theorem markedCubicIso_markRange (e : MarkedCubicIso K A B C D)
    (x : projectiveCurve K A B) :
    e.iso.hom x ∈ Set.range (mark K C D) ↔ x ∈ Set.range (mark K A B) := by
  have hPoint (s : Spec (CommRingCat.of K)) : e.iso.hom (mark K A B s) = mark K C D s := by
    change (mark K A B ≫ e.iso.hom) s = _
    rw [e.marks 0]
  constructor
  · rintro ⟨s, hs⟩
    exact ⟨s, e.iso.schemeIsoToHomeo.injective ((hPoint s).trans hs)⟩
  · rintro ⟨s, rfl⟩
    exact ⟨s, (hPoint s).symm⟩

private theorem markedCubicIso_affineOpen (e : MarkedCubicIso K A B C D)
    (x : projectiveCurve K A B) : e.iso.hom x ∈ chartOpen K C D 2 ↔ x ∈ chartOpen K A B 2 := by
  classical
  have hAff (r s : K) (z : projectiveCurve K r s) :
      z ∈ chartOpen K r s 2 ↔ z ∉ Set.range (mark K r s) := by
    rw [range_mark_eq_complement_affineChart]
    exact not_not.symm
  rw [hAff, hAff, markedCubicIso_markRange]

private theorem markedCubicIso_affineRange (e : MarkedCubicIso K A B C D) :
    Set.range (intoCurve K A B 2 ≫ e.iso.hom) = Set.range (intoCurve K C D 2) := by
  rw [← Scheme.Hom.coe_opensRange (intoCurve K C D 2), affineRestriction_intoCurve_opensRange]
  ext t
  constructor
  · rintro ⟨x, rfl⟩
    have hx : intoCurve K A B 2 x ∈ chartOpen K A B 2 := by
      rw [← affineRestriction_intoCurve_opensRange]
      exact ⟨x, rfl⟩
    rw [Scheme.Hom.comp_apply]
    exact (markedCubicIso_affineOpen K A B C D e _).mpr hx
  · intro ht
    obtain ⟨x, rfl⟩ := e.iso.schemeIsoToHomeo.surjective t
    change e.iso.hom x ∈ chartOpen K C D 2 at ht
    have hx := (markedCubicIso_affineOpen K A B C D e x).mp ht
    rw [← affineRestriction_intoCurve_opensRange] at hx
    obtain ⟨p, rfl⟩ := hx
    exact ⟨p, rfl⟩

/-- Restriction to the two actual affine complements of the marked points. -/
def markedCubicIso_affine (e : MarkedCubicIso K A B C D) :
    Spec (CommRingCat.of (chartRing K A B 2)) ≅ Spec (CommRingCat.of (chartRing K C D 2)) :=
  IsOpenImmersion.isoOfRangeEq (intoCurve K A B 2 ≫ e.iso.hom) (intoCurve K C D 2)
    (markedCubicIso_affineRange K A B C D e)

theorem markedCubicIso_affine_comp (e : MarkedCubicIso K A B C D) :
    (markedCubicIso_affine K A B C D e).hom ≫ intoCurve K C D 2 = intoCurve K A B 2 ≫ e.iso.hom :=
  IsOpenImmersion.isoOfRangeEq_hom_fac _ _ _

theorem markedCubicIso_affine_symm (e : MarkedCubicIso K A B C D) :
    markedCubicIso_affine K C D A B e.symm = (markedCubicIso_affine K A B C D e).symm := by
  let f := markedCubicIso_affine K A B C D e
  have h : f.inv ≫ intoCurve K A B 2 = intoCurve K C D 2 ≫ e.iso.inv := by
    apply (cancel_epi f.hom).mp
    rw [Iso.hom_inv_id_assoc, ← Category.assoc, markedCubicIso_affine_comp, Category.assoc,
      Iso.hom_inv_id, Category.comp_id]
  apply Iso.ext
  apply (cancel_mono (intoCurve K A B 2)).mp
  exact (markedCubicIso_affine_comp K C D A B e.symm).trans h.symm

private theorem markedCubicIso_affine_ground (e : MarkedCubicIso K A B C D) :
    (markedCubicIso_affine K A B C D e).hom ≫ Spec.map (CommRingCat.ofHom (chartGround K C D 2)) =
      Spec.map (CommRingCat.ofHom (chartGround K A B 2)) := by
  rw [← intoCurve_toBase K C D 2, ← Category.assoc, markedCubicIso_affine_comp, Category.assoc,
    e.hom_over, intoCurve_toBase]

def markedCubicIso_affineRingEquiv (e : MarkedCubicIso K A B C D) :
    chartRing K C D 2 ≃+* chartRing K A B 2 := by
  let f := markedCubicIso_affine K A B C D e
  have h₁ : Spec.preimage f.inv ≫ Spec.preimage f.hom = 𝟙 _ := by
    rw [← Spec.preimage_comp, f.hom_inv_id, Spec.preimage_id]
  have h₂ : Spec.preimage f.hom ≫ Spec.preimage f.inv = 𝟙 _ := by
    rw [← Spec.preimage_comp, f.inv_hom_id, Spec.preimage_id]
  exact RingEquiv.ofRingHom (Spec.preimage f.hom).hom (Spec.preimage f.inv).hom
    (congrArg CommRingCat.Hom.hom h₁) (congrArg CommRingCat.Hom.hom h₂)

theorem markedCubicIso_affineRingEquiv_ground (e : MarkedCubicIso K A B C D) (r : K) :
    markedCubicIso_affineRingEquiv K A B C D e (chartGround K C D 2 r) = chartGround K A B 2 r := by
  have h := congrArg Spec.preimage (markedCubicIso_affine_ground K A B C D e)
  simp only [Spec.preimage_comp, Spec.preimage_map] at h
  exact congrArg (fun m : CommRingCat.of K ⟶ CommRingCat.of (chartRing K A B 2) => m r) h

/-- Pullback expressed in the two actual monic affine algebras. -/
def markedCubicIso_affineAlgEquiv (e : MarkedCubicIso K A B C D) :
    zChartAlgebra C D ≃ₐ[K] zChartAlgebra A B := by
  let z := zChartEquiv K A B
  let w := zChartEquiv K C D
  let f := markedCubicIso_affineRingEquiv K A B C D e
  refine { (w.symm.trans f).trans z with commutes' := fun r => ?_ }
  change z (f (w.symm (algebraMap K (zChartAlgebra C D) r))) = _
  rw [← zChartEquiv_ground K C D r, RingEquiv.symm_apply_apply,
    markedCubicIso_affineRingEquiv_ground, zChartEquiv_ground]

theorem markedCubicIso_affineAlgEquiv_symm (e : MarkedCubicIso K A B C D) :
    markedCubicIso_affineAlgEquiv K C D A B e.symm =
      (markedCubicIso_affineAlgEquiv K A B C D e).symm := by
  apply AlgEquiv.ext
  intro r
  change zChartEquiv K C D ((Spec.preimage (markedCubicIso_affine K C D A B e.symm).hom).hom
      ((zChartEquiv K A B).symm r)) =
    zChartEquiv K C D ((Spec.preimage (markedCubicIso_affine K A B C D e).inv).hom
      ((zChartEquiv K A B).symm r))
  rw [markedCubicIso_affine_symm]
  rfl

/-- The two original dense affine coordinates detect equality of the genuine marked isomorphisms. -/
theorem markedCubicIso_affineAlgEquiv_injective :
    Function.Injective (markedCubicIso_affineAlgEquiv K A B C D) := by
  intro e f h
  let z := zChartEquiv K A B
  let w := zChartEquiv K C D
  have hRing : markedCubicIso_affineRingEquiv K A B C D e =
      markedCubicIso_affineRingEquiv K A B C D f := by
    apply RingEquiv.ext
    intro r
    apply z.injective
    have hr := DFunLike.congr_fun h (w r)
    change z (markedCubicIso_affineRingEquiv K A B C D e (w.symm (w r))) =
      z (markedCubicIso_affineRingEquiv K A B C D f (w.symm (w r))) at hr
    simpa only [RingEquiv.symm_apply_apply] using hr
  have hSpec : (markedCubicIso_affine K A B C D e).hom =
      (markedCubicIso_affine K A B C D f).hom := by
    have hm : Spec.preimage (markedCubicIso_affine K A B C D e).hom =
        Spec.preimage (markedCubicIso_affine K A B C D f).hom := by
      apply CommRingCat.hom_ext
      exact congrArg RingEquiv.toRingHom hRing
    simpa only [Spec.map_preimage] using congrArg Spec.map hm
  have hComp : intoCurve K A B 2 ≫ e.iso.hom = intoCurve K A B 2 ≫ f.iso.hom := calc
    _ = (markedCubicIso_affine K A B C D e).hom ≫ intoCurve K C D 2 :=
      (markedCubicIso_affine_comp K A B C D e).symm
    _ = (markedCubicIso_affine K A B C D f).hom ≫ intoCurve K C D 2 := by rw [hSpec]
    _ = _ := markedCubicIso_affine_comp K A B C D f
  let : IsProper (toBase K C D) := toBase_isProper K C D
  apply MarkedFamilyIso.ext_iso
  apply Iso.ext
  exact shortCubic_hom_ext_of_affineChart K A B (toBase K C D)
    (e.hom_over.trans f.hom_over.symm) hComp

end WP.AlgebraicGeometry.MarkedCurves.WeierstrassProjective
