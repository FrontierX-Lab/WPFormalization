import Papers.WP.Proof.Spectral.Huang.ActualNonsimpleSecondPartition.Overlap
import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.SimpleWaistBorel
import Papers.WP.Proof.Local.FullWordCut.AxisSets

/-! Borel intersection of the two original primitive geodesic images. -/

noncomputable section
set_option autoImplicit false
set_option warningAsError true

universe u v

namespace WP.V5.NSSecond

open Set MeasureTheory
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation
open WP.V5.Local.BasedCarrier WP.V5.Local.FullWordCut WP.V5.Local.AxisIntersection
open WP.V5.Local.DeckPathBorel WP.V5.Local.ConformalWitness.ScreenedFiniteCap
open scoped UpperHalfPlane MatrixGroups ENNReal

/-- The closed primitive images meet precisely when an actual translate
of one of the two axes meets the other axially lifted curve. -/
def pairAxesMeet (Γ : SurfaceGroup) (a b : PSL2) : Prop :=
  ∃ h ∈ Γ.val.group, (axisSet a ∩ axisSet (h*b*h⁻¹)).Nonempty

theorem measurableSet_pairAxesMeet :
    MeasurableSet {p : SurfaceGroup × (PSL2 × PSL2) | pairAxesMeet p.1 p.2.1 p.2.2} := by
  let S := SurfaceGroup × (PSL2 × PSL2)
  let E : Set (S × PSL2) := {p |
    (axisSet p.1.2.1 ∩ axisSet (p.2*p.1.2.2*p.2⁻¹)).Nonempty}
  have hE : MeasurableSet E := measurableSet_axisIntersection_of_measurable _ _
    measurable_fst.snd.fst ((measurable_snd.mul measurable_fst.snd.snd).mul measurable_snd.inv)
  exact measurableSet_exists_deck Prod.fst measurable_fst E hE

/-- The intersection event descends through the actual common conjugacy
of the deck group and the two chosen representatives. -/
theorem pairAxesMeet_conjugacy {Γ Δ : SurfaceGroup} (C a b : PSL2)
    (hC : Γ.val.group.map (MulAut.conj C).toMonoidHom = Δ.val.group) :
    pairAxesMeet Δ (C*a*C⁻¹) (C*b*C⁻¹) ↔ pairAxesMeet Γ a b := by
  have hHit (d : PSL2) :
      (axisSet (C*a*C⁻¹) ∩ axisSet ((C*d*C⁻¹)*(C*b*C⁻¹)*(C*d*C⁻¹)⁻¹)).Nonempty ↔
        (axisSet a ∩ axisSet (d*b*d⁻¹)).Nonempty := by
    rw [show (C*d*C⁻¹)*(C*b*C⁻¹)*(C*d*C⁻¹)⁻¹ = C*(d*b*d⁻¹)*C⁻¹ by group]
    rw [axisSet_conjugate,axisSet_conjugate,← Set.image_inter (isometry_smul ℍ C).injective]
    exact Set.image_nonempty
  constructor
  · rintro ⟨d,hd,h⟩
    rw [← hC] at hd
    obtain ⟨e,he,rfl⟩ := hd
    exact ⟨e,he,(hHit e).mp h⟩
  · rintro ⟨d,hd,h⟩
    refine ⟨C*d*C⁻¹,?_ ,(hHit d).mpr h⟩
    rw [← hC]
    exact ⟨d,hd,rfl⟩

/-- Use the given physical axis and the exact effective deck dictionary. -/
def primitiveAxisCode (B : BorderedGeometry.{u, v}) (γ : B.curves.Primitive) : PSL2 :=
  ((sourceDeckEquiv B.surface).symm (B.curves.representative γ).deck : PSL2)

private theorem primitiveAxisCode_translates (B : BorderedGeometry.{u, v})
    (γ : B.curves.Primitive) (s : ℝ) :
    primitiveAxisCode B γ • (B.curves.representative γ).axis s =
      (B.curves.representative γ).axis (s+B.curves.length γ) := by
  let d := (sourceDeckEquiv B.surface).symm (B.curves.representative γ).deck
  change (d : PSL2) • (B.curves.representative γ).axis s = _
  rw [← sourceDeckEquiv_action, MulEquiv.apply_symm_apply]
  exact (B.curves.representative γ).translates s

theorem primitiveAxisCode_axis_eq (B : BorderedGeometry.{u, v}) (γ : B.curves.Primitive) :
    axisSet (primitiveAxisCode B γ) = range (B.curves.representative γ).axis :=
  axisSet_eq_range _ _ (B.curves.representative γ).isometry _ (B.curves.representative γ).period_pos
    (primitiveAxisCode_translates B γ)

theorem primitiveAxisCode_length_eq (B : BorderedGeometry.{u, v}) (γ : B.curves.Primitive) :
    pslWaistLength (primitiveAxisCode B γ) = B.curves.length γ :=
  pslWaistLength_eq_period _ _ (B.curves.representative γ).isometry _
    (B.curves.representative γ).period_pos (primitiveAxisCode_translates B γ)

private theorem source_projection_eq_iff_project (S : QuotientSurface.{u})
    (h : DeckRegularity S) {z w : ℍ} (hz : z ∈ S.domain) (hw : w ∈ S.domain) :
    S.project z = S.project w ↔
      projection (sourceGroup S h) z = projection (sourceGroup S h) w := by
  rw [S.fibers z hz w hw, projection_eq_iff]
  constructor
  · rintro ⟨a,ha⟩
    refine ⟨(sourceDeckEquiv S).symm a,?_⟩
    change ((sourceDeckEquiv S).symm a : PSL2) • z = w
    rwa [← sourceDeckEquiv_action, MulEquiv.apply_symm_apply]
  · rintro ⟨a,ha⟩
    let b : sourceDeck S := a
    refine ⟨sourceDeckEquiv S b,?_⟩
    exact (sourceDeckEquiv_action S b z).trans ha

/-- The same ambient or convex-core projected curve is simple exactly
when its native PSL axis has no non-periodic deck intersections. -/
theorem simpleTrace_iff_primitiveAxisCode (B : BorderedGeometry.{u, v})
    (h : DeckRegularity B.surface) (γ : B.curves.Primitive) :
    SimpleTrace B γ ↔ hasSimpleWaistTrace (sourceGroup B.surface h) (primitiveAxisCode B γ) := by
  let Γ := sourceGroup B.surface h
  let f := (B.curves.representative γ).axis
  have hMem : primitiveAxisCode B γ ∈ Γ.val.group :=
    ((sourceDeckEquiv B.surface).symm (B.curves.representative γ).deck).property
  rw [hasSimpleWaistTrace_iff_proj_injective Γ _ hMem f (B.curves.representative γ).isometry _
    (B.curves.representative γ).period_pos (primitiveAxisCode_translates B γ)]
  change InjOn (B.surface.project ∘ f) _ ↔ InjOn (projection Γ ∘ f) _
  constructor <;> intro hf s hs t ht he <;> apply hf hs ht
  · exact (source_projection_eq_iff_project B.surface h
      ((B.curves.representative γ).in_domain s) ((B.curves.representative γ).in_domain t)).mpr he
  · exact (source_projection_eq_iff_project B.surface h
      ((B.curves.representative γ).in_domain s) ((B.curves.representative γ).in_domain t)).mp he

/-- The Borel native event is for exactly the original intersecting
(or coincident) traces, even on a partial convex-core presentation. -/
theorem trace_nondisjoint_iff_pairAxesMeet (B : BorderedGeometry.{u, v})
    (h : DeckRegularity B.surface) (γ δ : B.curves.Primitive) :
    ¬Disjoint (B.curves.trace γ) (B.curves.trace δ) ↔
      pairAxesMeet (sourceGroup B.surface h) (primitiveAxisCode B γ) (primitiveAxisCode B δ) := by
  rw [Set.not_disjoint_iff_nonempty_inter]
  constructor
  · rintro ⟨p,⟨_,⟨s,rfl⟩,h₀⟩,⟨_,⟨t,rfl⟩,h₁⟩⟩
    have hp := (source_projection_eq_iff_project B.surface h
      ((B.curves.representative δ).in_domain t) ((B.curves.representative γ).in_domain s)).mp
        (h₁.trans h₀.symm)
    obtain ⟨a,ha⟩ := (projection_eq_iff (sourceGroup B.surface h) _ _).mp hp
    refine ⟨a.val,a.property,(B.curves.representative γ).axis s,?_⟩
    rw [axisSet_conjugate,primitiveAxisCode_axis_eq B γ,primitiveAxisCode_axis_eq B δ]
    exact ⟨mem_range_self s,⟨_,mem_range_self t,ha⟩⟩
  · rintro ⟨a,ha,z,hz₀,hz₁⟩
    rw [axisSet_conjugate, primitiveAxisCode_axis_eq] at hz₁
    rw [primitiveAxisCode_axis_eq] at hz₀
    obtain ⟨s,rfl⟩ := hz₀
    obtain ⟨_,⟨t,rfl⟩,ht⟩ := hz₁
    have hProj := (projection_eq_iff (sourceGroup B.surface h)
      ((B.curves.representative δ).axis t) ((B.curves.representative γ).axis s)).mpr
        ⟨⟨a,ha⟩,ht⟩
    have hEq := (source_projection_eq_iff_project B.surface h
      ((B.curves.representative δ).in_domain t) ((B.curves.representative γ).in_domain s)).mpr hProj
    exact ⟨_,⟨_,mem_range_self s,rfl⟩,⟨_,mem_range_self t,hEq⟩⟩

end WP.V5.NSSecond
