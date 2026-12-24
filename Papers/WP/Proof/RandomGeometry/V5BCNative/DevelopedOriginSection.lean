import Papers.WP.Proof.Geometry.ParabolicOrbitHighWindow
import Papers.WP.Proof.Geometry.UnitCuspGeometry

/-! The original width-one origin cusp has a canonical one-period lift of
each quotient point of the actual surface, chosen by nearest horocycle. -/

noncomputable section
set_option autoImplicit false
open Set Metric MeasureTheory
open scoped UpperHalfPlane MatrixGroups Pointwise Topology
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicMargulis
open WP.Geometry.HyperbolicModel.Axial.AxisClassification
open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicDirichlet

namespace WP.V5.Brownian.BC

variable (Γ : Subgroup SL(2, ℝ))

/-- A height-maximizing lift on one half-open period of the original origin
cusp. Among ties we choose the leftmost lift on that same period. -/
def originSectionRegion (P : SL(2, ℝ)) : Set ℍ :=
  {z | (P⁻¹ • z).re ∈ Ico (0 : ℝ) 1 ∧
    (∀ a : Γ, (P⁻¹ • (a • z)).im ≤ (P⁻¹ • z).im) ∧
    (∀ a : Γ, (P⁻¹ • (a • z)).re ∈ Ico (0 : ℝ) 1 →
      (P⁻¹ • (a • z)).im = (P⁻¹ • z).im →
      (P⁻¹ • z).re ≤ (P⁻¹ • (a • z)).re)}

private theorem unit_cusp_orbit_height_bound [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (P : SL(2, ℝ)) (p : Γ) (hp : p ∈ primitiveParabolics Γ)
    (hForm : inFrame P p = unipotent 1 ∨ inFrame P p = -unipotent 1)
    (z : ℍ) (a : Γ) : (P⁻¹ • (a • z)).im ≤ max (P⁻¹ • z).im (P⁻¹ • z).im⁻¹ := by
  by_cases ha : a ∈ Subgroup.zpowers p
  · obtain ⟨n,rfl⟩ := ha
    have h := framed_orbit_zpow Γ P p 1 hForm z 1 n
    rw [mul_one,one_smul] at h
    rw [h,UpperHalfPlane.vadd_im]
    exact le_max_left _ _
  · have h := actual_unit_cusp_other_translate_height Γ P p a hp hForm ha (P⁻¹ • z)
    change (P⁻¹ • ((a : SL(2, ℝ)) • z)).im ≤ _
    simpa only [inFrame,mul_smul,smul_inv_smul] using h.trans (le_max_right _ _)

/-- Every point of the actual original orbit has a height-maximizing lift
in the one-period origin frame, even when it is a cusp point. The maximum
comes from a finite window in that orbit of the given point. -/
theorem exists_originSectionRegion_lift [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (P : SL(2, ℝ)) (p : Γ) (hp : p ∈ primitiveParabolics Γ)
    (hForm : inFrame P p = unipotent 1 ∨ inFrame P p = -unipotent 1)
    (o : ℍ) : ∃ a : Γ, a • o ∈ originSectionRegion Γ P := by
  classical
  let site (a : Γ) : ℍ := P⁻¹ • (a • o)
  let y₀ := (P⁻¹ • o).im
  let Y := max y₀ y₀⁻¹
  let candidates : Set Γ := {a | (site a).re ∈ Ico (0 : ℝ) 1 ∧ y₀ ≤ (site a).im}
  have hHeight (a : Γ) : (site a).im ≤ Y :=
    unit_cusp_orbit_height_bound Γ P p hp hForm o a
  have hRed (a : Γ) : ∃ b : Γ, (site b).re ∈ Ico (0 : ℝ) 1 ∧ (site b).im = (site a).im := by
    obtain ⟨n,hn⟩ := exists_signed_period_reduce 1 one_ne_zero 0 (site a).re
    refine ⟨p ^ n * a,?_⟩
    have h := framed_orbit_zpow Γ P p 1 hForm o a n
    change site (p ^ n * a) = _ at h
    rw [h,UpperHalfPlane.vadd_re,UpperHalfPlane.vadd_im]
    refine ⟨?_,rfl⟩
    change (↑n * 1 + (site a).re) ∈ Ico (0 : ℝ) 1
    simpa only [mem_Ico,add_comm ((n : ℝ) * 1),abs_one,zero_add] using hn
  have hFinite : candidates.Finite := by
    let box := Icc (0 : ℝ) 1 ×ˢ Icc (Real.log y₀) (Real.log Y)
    let K := (cuspCoordinates P).symm '' box
    have hK : IsCompact K := (isCompact_Icc.prod isCompact_Icc).image
      (cuspCoordinates P).symm.continuous
    apply (ProperlyDiscontinuousSMul.finite_disjoint_inter_image (Γ := Γ) (K := {o}) (L := K)
      isCompact_singleton hK).subset
    intro a ha
    refine ⟨a • o,⟨o,by simp,rfl⟩,cuspCoordinates P (a • o),?_,
      (cuspCoordinates P).symm_apply_apply _⟩
    change (site a).re ∈ Icc (0 : ℝ) 1 ∧ Real.log (site a).im ∈ Icc (Real.log y₀) (Real.log Y)
    exact ⟨Ico_subset_Icc_self ha.1,
      ⟨Real.log_le_log (P⁻¹ • o).im_pos ha.2,Real.log_le_log (site a).im_pos (hHeight a)⟩⟩
  let F := hFinite.toFinset
  have hF (a : Γ) : a ∈ F ↔ a ∈ candidates := hFinite.mem_toFinset
  have hNonempty : F.Nonempty := by
    obtain ⟨b,hb,he⟩ := hRed 1
    have he' : (site b).im = y₀ := by rw [he]; simp [site,y₀]
    exact ⟨b,(hF b).mpr ⟨hb,he'.ge⟩⟩
  obtain ⟨a,ha,hMax⟩ := Finset.exists_max_image F (fun a => (site a).im) hNonempty
  let Fmax := F.filter (fun b => (site b).im = (site a).im)
  obtain ⟨b,hb,hLeft⟩ := Finset.exists_max_image Fmax (fun b => -(site b).re)
    ⟨a,Finset.mem_filter.mpr ⟨ha,rfl⟩⟩
  obtain ⟨hbF,hbHeight⟩ := Finset.mem_filter.mp hb
  have hbCand := (hF b).mp hbF
  have hAll (a' : Γ) : (site a').im ≤ (site b).im := by
    by_cases ha' : y₀ ≤ (site a').im
    · obtain ⟨b',hb',he'⟩ := hRed a'
      rw [← he',hbHeight]
      exact hMax b' ((hF b').mpr ⟨hb',he'.symm ▸ ha'⟩)
    · exact (le_of_not_ge ha').trans hbCand.2
  refine ⟨b,hbCand.1,?_,?_⟩
  · intro a'
    simpa only [site,mul_smul] using hAll (a' * b)
  · intro a' hRange hSame
    change (site b).re ≤ (P⁻¹ • (a' • (b • o))).re
    rw [← mul_smul]
    have hRange' : (site (a' * b)).re ∈ Ico (0 : ℝ) 1 := by
      simpa only [site,mul_smul] using hRange
    have hSame' : (site (a' * b)).im = (site b).im := by
      simpa only [site,mul_smul] using hSame
    have hC : a' * b ∈ Fmax := Finset.mem_filter.mpr
      ⟨(hF _).mpr ⟨hRange',hSame'.symm ▸ hbCand.2⟩,hSame'.trans hbHeight⟩
    exact neg_le_neg_iff.mp (hLeft _ hC)

/-- The tie rule makes the point on the original quotient lift uniquely. -/
theorem originSectionRegion_injOn (P : SL(2, ℝ)) :
    InjOn (OrbitSurface.projection Γ) (originSectionRegion Γ P) := by
  intro z hz w hw hEqual
  obtain ⟨a,ha⟩ := (OrbitSurface.projection_eq_iff Γ z w).mp hEqual
  have hb : a⁻¹ • w = z := by rw [← ha,inv_smul_smul]
  have hHeight : (P⁻¹ • w).im = (P⁻¹ • z).im := by
    apply le_antisymm
    · simpa only [ha] using hz.2.1 a
    · simpa only [hb] using hw.2.1 a⁻¹
  have hReal : (P⁻¹ • z).re = (P⁻¹ • w).re := by
    apply le_antisymm
    · simpa only [ha] using hz.2.2 a (by simpa only [ha] using hw.1) (by simpa only [ha] using hHeight)
    · simpa only [hb] using hw.2.2 a⁻¹ (by simpa only [hb] using hz.1) (by simpa only [hb] using hHeight.symm)
  apply (isometry_smul ℍ P⁻¹).injective
  exact UpperHalfPlane.ext (Complex.ext hReal hHeight.symm)

/-- The one-period maximum and its tie rule are Borel predicates on a
measurable countable list of actual framed orbit points. -/
theorem measurableSet_originSectionComparisons {A J : Type*} [MeasurableSpace A] [Countable J]
    (base : A → ℍ) (hBase : Measurable base) (site : J → A → ℍ)
    (hSite : ∀ j, Measurable (site j)) :
    MeasurableSet {x | (base x).re ∈ Ico (0 : ℝ) 1 ∧
      (∀ j, (site j x).im ≤ (base x).im) ∧
      (∀ j, (site j x).re ∈ Ico (0 : ℝ) 1 →
        (site j x).im = (base x).im → (base x).re ≤ (site j x).re)} := by
  have hI (a : J) : Measurable (fun x => (site a x).im) :=
    UpperHalfPlane.continuous_im.measurable.comp (hSite a)
  have hR (a : J) : Measurable (fun x => (site a x).re) :=
    UpperHalfPlane.continuous_re.measurable.comp (hSite a)
  have hBI : Measurable (fun x => (base x).im) :=
    UpperHalfPlane.continuous_im.measurable.comp hBase
  have hBR : Measurable (fun x => (base x).re) :=
    UpperHalfPlane.continuous_re.measurable.comp hBase
  have hRange (a : J) : MeasurableSet {x | (site a x).re ∈ Ico (0 : ℝ) 1} :=
    hR a measurableSet_Ico
  have hMax : MeasurableSet {x | ∀ a, (site a x).im ≤ (base x).im} := by
    rw [ofPred_forall]
    exact MeasurableSet.iInter (fun a => measurableSet_le (hI a) hBI)
  have hTie : MeasurableSet {x | ∀ a, (site a x).re ∈ Ico (0 : ℝ) 1 →
      (site a x).im = (base x).im → (base x).re ≤ (site a x).re} := by
    rw [ofPred_forall]
    apply MeasurableSet.iInter
    intro a
    have hSet : {x | (site a x).re ∈ Ico (0 : ℝ) 1 →
        (site a x).im = (base x).im → (base x).re ≤ (site a x).re} =
        {x | (site a x).re ∈ Ico (0 : ℝ) 1 ∧ (site a x).im = (base x).im}ᶜ ∪
        {x | (base x).re ≤ (site a x).re} := by
      ext x
      simp only [mem_ofPred_eq, mem_union, mem_compl_iff, not_and_or]
      tauto
    rw [hSet]
    exact (((hRange a).inter (measurableSet_eq_fun (hI a) hBI)).compl).union
      (measurableSet_le hBR (hR a))
  exact (hBR measurableSet_Ico).inter (hMax.inter hTie)

/-- The origin lift is selected by countably many Borel comparisons of
the actual orbit, including the deterministic choice on tie loci. -/
theorem measurableSet_originSectionRegion [DiscreteTopology Γ] (P : SL(2, ℝ)) :
    MeasurableSet (originSectionRegion Γ P) := by
  apply measurableSet_originSectionComparisons (fun z => P⁻¹ • z)
    (isometry_smul ℍ P⁻¹).continuous.measurable (fun (a : Γ) z => P⁻¹ • (a • z))
  intro a
  change Measurable (fun z : ℍ => P⁻¹ • ((a : SL(2, ℝ)) • z))
  exact (isometry_smul ℍ P⁻¹).continuous.measurable.comp
    (isometry_smul ℍ (a : SL(2, ℝ))).continuous.measurable

/-- The Borel section of the quotient given by the true origin cusp
height and the width-one period. The forward map is literally projection. -/
def originSectionEquiv [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (P : SL(2, ℝ)) (p : Γ) (hp : p ∈ primitiveParabolics Γ)
    (hForm : inFrame P p = unipotent 1 ∨ inFrame P p = -unipotent 1) :
    originSectionRegion Γ P ≃ᵐ OrbitSurface Γ := by
  let f : originSectionRegion Γ P → OrbitSurface Γ := fun z => OrbitSurface.projection Γ z.val
  have hInj : Function.Injective f := fun z w h =>
    Subtype.ext (originSectionRegion_injOn Γ P z.property w.property h)
  have hSurj : Function.Surjective f := by
    intro q
    obtain ⟨z,rfl⟩ := OrbitSurface.projection_surjective Γ q
    obtain ⟨a,ha⟩ := exists_originSectionRegion_lift Γ P p hp hForm z
    exact ⟨⟨a • z,ha⟩,OrbitSurface.projection_smul Γ a z⟩
  let e := Equiv.ofBijective f ⟨hInj,hSurj⟩
  refine ⟨e,(OrbitSurface.measurable_projection Γ).comp measurable_subtype_coe,?_⟩
  intro s hs
  have hImage : MeasurableSet (Subtype.val '' s : Set ℍ) :=
    (measurableSet_originSectionRegion Γ P).subtype_image hs
  have hProjection := hImage.image_of_continuousOn_injOn
    (OrbitSurface.continuous_projection Γ).continuousOn
    ((originSectionRegion_injOn Γ P).mono (by rintro _ ⟨x,_,rfl⟩; exact x.property))
  have hEq : e.symm ⁻¹' s = OrbitSurface.projection Γ '' (Subtype.val '' s) := by
    ext q
    constructor
    · intro hq
      exact ⟨(e.symm q).val,⟨e.symm q,hq,rfl⟩,e.apply_symm_apply q⟩
    · rintro ⟨_,⟨x,hx,rfl⟩,rfl⟩
      change e.symm (e x) ∈ s
      rwa [e.symm_apply_apply]
  rwa [hEq]

end WP.V5.Brownian.BC
