import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.LiteralPinchingCyclicMeasure
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.LiteralUnitCuspArea
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.PhysicalCutoffTransition

/-! The literal cyclic area coordinate descends to the original model,
with the same finite physical transition at a marked or ordinary end. -/

noncomputable section
set_option autoImplicit false

open Set Filter MeasureTheory
open scoped MatrixGroups UpperHalfPlane Topology

namespace WP.V5.Spectral.SchulzeExact

open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps Axial AxisClassification
open WP.V5.Stage1.FermiCollar WP.Geometry.HyperbolicMargulis

private theorem exists_quotient_continuous_cyclic_radial
    (H : Subgroup SL(2, ℝ)) (a : ℍ → ℝ) (ha : Continuous a)
    (hInv : ∀ (g : H) (x : ℍ), a (g • x) = a x) :
    ∃ r : OrbitSurface H → ℝ, Continuous r ∧ ∀ x, r (OrbitSurface.projection H x) = a x := by
  let r : OrbitSurface H → ℝ := Quotient.lift a (by
    intro x y h
    obtain ⟨g,hg⟩ := (OrbitSurface.projection_eq_iff H x y).mp (Quotient.sound h)
    exact (hg ▸ hInv g x).symm)
  exact ⟨r,(OrbitSurface.continuous_iff H r).mpr ha,fun _ => rfl⟩

/-- The exact signed area of the positive marked cylinder is an original
continuous quotient coordinate, fixed by every actual deck repetition. -/
theorem exists_actual_positive_marked_cyclic_radial (s : ℝ) (hs : 0 < s) :
    let g := literalPinchingMarkedWord s
    let H := Subgroup.zpowers g
    ∃ r : OrbitSurface H → ℝ, Continuous r ∧ ∀ a t,
      r (OrbitSurface.projection H (literalPositivePinchingPoint s hs a t)) = a := by
  intro g H
  let E : (ℝ × ℝ) ≃ₜ ℍ := (pinchingAreaHomeomorph s hs.ne').symm.trans
    ((physicalFermiHomeomorph s hs.ne').trans
      (Homeomorph.smul (literalPositivePinchingFermiFrame s hs)))
  have hE (a t : ℝ) : E (a,t) = literalPositivePinchingPoint s hs a t := rfl
  let a (x : ℍ) := (E.symm x).1
  have ha : Continuous a := continuous_fst.comp E.symm.continuous
  have hInv (γ : H) (x : ℍ) : a (γ • x) = a x := by
    have hg : (γ : SL(2, ℝ)) ∈ Subgroup.zpowers g⁻¹ := by
      rw [Subgroup.zpowers_inv]
      exact γ.property
    obtain ⟨n,hn⟩ := Subgroup.mem_zpowers_iff.mp hg
    let p := E.symm x
    have hx : E (p.1,p.2) = x := E.apply_symm_apply x
    have hγ : γ • x = E (p.1,p.2+n) := by
      change (γ : SL(2, ℝ)) • x = _
      rw [← hn,← hx,hE,hE]
      exact literal_positive_pinching_deck_zpow s hs p.1 p.2 n
    change (E.symm (γ • x)).1 = (E.symm x).1
    rw [hγ,E.symm_apply_apply]
  obtain ⟨r,hr,hR⟩ := exists_quotient_continuous_cyclic_radial H a ha hInv
  refine ⟨r,hr,?_⟩
  intro b t
  rw [hR,← hE]
  exact congrArg Prod.fst (E.symm_apply_apply (b,t))

/-- In a literal signed width-one frame the reciprocal physical height
is the continuous actual area coordinate of the complete cyclic cusp. -/
theorem exists_actual_width_one_cyclic_radial (g P : SL(2, ℝ))
    (hForm : inFrame P g = unipotent 1 ∨ inFrame P g = -unipotent 1) :
    let H := Subgroup.zpowers g
    ∃ r : OrbitSurface H → ℝ, Continuous r ∧ (∀ q, 0 < r q) ∧
      ∀ a t, 0 < a → r (OrbitSurface.projection H
        (P • UpperHalfPlane.ofComplex ⟨t,a⁻¹⟩)) = a := by
  intro H
  let a (x : ℍ) := (P⁻¹ • x : ℍ).im⁻¹
  have hIm : Continuous (fun x : ℍ => (P⁻¹ • x : ℍ).im) :=
    UpperHalfPlane.continuous_im.comp (Homeomorph.smul P⁻¹).continuous
  have ha : Continuous a := hIm.inv₀ (fun x => (P⁻¹ • x : ℍ).im_ne_zero)
  have hInv (γ : H) (x : ℍ) : a (γ • x) = a x := by
    obtain ⟨n,hn⟩ := Subgroup.mem_zpowers_iff.mp γ.property
    let y := P⁻¹ • x
    have hy : P • y = x := by simp [y]
    change a ((γ : SL(2, ℝ)) • x) = a x
    rw [← hn,← hy,framed_parabolic_zpow P g 1 hForm,mul_one]
    simp only [a,inv_smul_smul,UpperHalfPlane.vadd_im]
  obtain ⟨r,hr,hR⟩ := exists_quotient_continuous_cyclic_radial H a ha hInv
  refine ⟨r,hr,?_,?_⟩
  · intro q
    obtain ⟨x,rfl⟩ := OrbitSurface.projection_surjective H q
    rw [hR]
    exact inv_pos.mpr (P⁻¹ • x : ℍ).im_pos
  · intro b t hb
    rw [hR]
    simp only [a,inv_smul_smul]
    rw [UpperHalfPlane.ofComplex_apply_of_im_pos (inv_pos.mpr hb)]
    exact inv_inv b

/-- Restricting the measured original model to either actual radial
transition gives exactly the restriction of its original area measure. -/
theorem measured_cyclic_radial_band {X : Type*} [MeasurableSpace X]
    (μ : Measure (ℝ × ℝ)) (ν : Measure X) (q : ℝ × ℝ → X)
    (hQ : MeasurePreserving q μ ν) (r : X → ℝ) (hr : Measurable r)
    (hR : ∀ᵐ x ∂μ, r (q x) = x.1) (A A₁ : ℝ) :
    MeasurePreserving q (μ.restrict (Icc A A₁ ×ˢ (univ : Set ℝ)))
      (ν.restrict (r ⁻¹' Icc A A₁)) := by
  have hB : MeasurableSet (r ⁻¹' Icc A A₁) := hr measurableSet_Icc
  refine ⟨hQ.measurable,?_⟩
  rw [← hQ.map_eq,Measure.restrict_map hQ.measurable hB]
  congr 1
  apply Measure.restrict_congr_set
  filter_upwards [hR] with x hx
  simp only [mem_preimage,hx,mem_prod,mem_univ,and_true]

end WP.V5.Spectral.SchulzeExact
