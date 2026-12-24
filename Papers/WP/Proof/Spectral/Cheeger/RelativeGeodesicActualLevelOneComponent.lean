import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicActualRegularLeafParametrizations
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicRegularLeafFlowClassification

/-! Classification of one original compact relative level component from its flow. -/

noncomputable section
set_option autoImplicit false
open Set Filter Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.Spectral.RelativeGeodesic

open WP.Geometry.HyperbolicModel ConvexDomain
open WP.External.ShortLoopStraighteningGeometry

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
variable [AddAction ℝ (OrbitSurface Γ)]

/-- A connected compact branch of the original regular flow gives one
original smooth closed loop or one transverse smooth proper arc. -/
theorem original_relative_level_component_of_flow
    (C : Set ℍ) (D : Set (Space Γ C)) (hD : IsCompact ((Subtype.val : Space Γ C → OrbitSurface Γ) '' D))
    (hConn : IsPreconnected ((Subtype.val : Space Γ C → OrbitSurface Γ) '' D))
    (x : OrbitSurface Γ) (hx : x ∈ (Subtype.val : Space Γ C → OrbitSurface Γ) '' D)
    (hOther : ∃ y ∈ (Subtype.val : Space Γ C → OrbitSurface Γ) '' D, y ≠ x)
    (hCont : Continuous (fun t : ℝ => t +ᵥ x))
    (hOpen : ∀ y ∈ (Subtype.val : Space Γ C → OrbitSurface Γ) '' D,
      IsOpenMap (flowTimeComponentMap ((Subtype.val : Space Γ C → OrbitSurface Γ) '' D) y))
    (hGood : ∀ t ∈ flowTimeComponent ((Subtype.val : Space Γ C → OrbitSurface Γ) '' D) x,
      regularOrbitCurveAt Γ (fun s : ℝ => s +ᵥ x) t ∧
      ((t +ᵥ x) ∈ interior (imageDomain Γ C) ↔
        t ∈ interior (flowTimeComponent ((Subtype.val : Space Γ C → OrbitSurface Γ) '' D) x)) ∧
      ((t +ᵥ x) ∉ interior (imageDomain Γ C) →
        orbitCurveTransverseAt Γ C (fun s : ℝ => s +ᵥ x) t)) :
    (∃ f : ClosedLoop (Space Γ C), f.Simple ∧ smoothClosedLoop Γ C f ∧
      f.trace ⊆ relativeInterior Γ C ∧ f.trace = D) ∨
    ∃ a : C(unitInterval, Space Γ C), smoothProperArc Γ C a ∧ range a = D := by
  let K := (Subtype.val : Space Γ C → OrbitSurface Γ) '' D
  let J := flowTimeComponent K x
  let p (t : ℝ) := t +ᵥ x
  have hK : K ⊆ imageDomain Γ C := by
    rintro _ ⟨y, _, rfl⟩
    exact y.property
  by_cases hJ : J = univ
  · obtain ⟨τ, hτ, hPeriod, hInj, hImage⟩ :=
      exists_least_period_of_entire_compact_flow_orbit K hD hConn hOpen x hx hCont hOther hJ
    have htJ (t : ℝ) : t ∈ J := by rw [hJ]; trivial
    have hReg (t : ℝ) : regularOrbitCurveAt Γ p t := (hGood t (htJ t)).1
    have hInt : K ⊆ interior (imageDomain Γ C) := by
      rw [← hImage]
      rintro _ ⟨t, _, rfl⟩
      apply ((hGood t (htJ t)).2.1).mpr
      change t ∈ interior J
      rw [hJ, interior_univ]
      trivial
    obtain ⟨f, hfSimple, hfSmooth, hfInterior, hfImage⟩ :=
      original_closed_loop_of_regular_orbit_period (Γ := Γ) (C := C) p hCont τ hτ hPeriod hInj hReg K hImage hInt
    exact Or.inl ⟨f, hfSimple, hfSmooth, hfInterior,
      (Set.image_injective.mpr Subtype.val_injective) hfImage⟩
  · obtain ⟨a,b, hab, hI, hInj, hImage⟩ :=
      exists_interval_parametrization_of_proper_flow_time_component K hD hConn hOpen
        x hx hCont hOther hJ
    have ha : a ∈ J := by
      change a ∈ flowTimeComponent K x
      rw [hI]
      exact ⟨le_rfl, hab.le⟩
    have hb : b ∈ J := by
      change b ∈ flowTimeComponent K x
      rw [hI]
      exact ⟨hab.le, le_rfl⟩
    have haB : p a ∉ interior (imageDomain Γ C) := by
      rw [(hGood a ha).2.1, hI, interior_Icc]
      simp
    have hbB : p b ∉ interior (imageDomain Γ C) := by
      rw [(hGood b hb).2.1, hI, interior_Icc]
      simp
    have hReg (t : ℝ) (ht : t ∈ Icc a b) : regularOrbitCurveAt Γ p t :=
      (hGood t (hI.symm ▸ ht)).1
    have hCls (t : ℝ) (ht : t ∈ Icc a b) : p t ∈ imageDomain Γ C :=
      hK (hImage ▸ mem_image_of_mem p ht)
    have hInt (t : ℝ) (ht : t ∈ Ioo a b) : p t ∈ interior (imageDomain Γ C) :=
      ((hGood t (hI.symm ▸ Ioo_subset_Icc_self ht)).2.1).mpr (by rwa [hI, interior_Icc])
    obtain ⟨v, hv, hvImage⟩ := original_proper_arc_of_regular_orbit_interval (Γ := Γ) (C := C) p hCont
      a b hab hInj hReg ((hGood a ha).2.2 haB) ((hGood b hb).2.2 hbB) hCls hInt haB hbB
    exact Or.inr ⟨v, hv, (Set.image_injective.mpr Subtype.val_injective) (hvImage.trans hImage)⟩

end WP.Spectral.RelativeGeodesic
