import Papers.WP.Proof.Local.BorderedSource.RootedCoreCoordinates
import Papers.WP.Proof.Local.BorderedSource.RootedCuff
import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.SimpleWaistBorel
import Papers.WP.Proof.Local.FullWordCut.AxisSets

/-! The one-cuff weighted cut statistic is a function of the embedded
convex core, with the same primitive classes, periods and rooted areas. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Local.BorderedSource

open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.BasedCarrier
open WP.V5.Local.CoreCover WP.V5.Local.ConformalWitness.ScreenedFiniteCap
open WP.V5.Local.FullWordCut

private theorem simple_waist_inv (Γ : SurfaceGroup) (a : PSL2) :
    hasSimpleWaistTrace Γ a⁻¹ ↔ hasSimpleWaistTrace Γ a := by
  have hAxis (b : PSL2) : axisSet (b*a⁻¹*b⁻¹) = axisSet (b*a*b⁻¹) := by
    rw [show b*a⁻¹*b⁻¹ = (b*a*b⁻¹)⁻¹ by group,axisSet_inv]
  unfold hasSimpleWaistTrace
  simp only [axisSet_inv,hAxis]
  have hPower (b : PSL2) : (∃ n : ℤ, b = a⁻¹ ^ n) ↔ ∃ n : ℤ, b = a ^ n := by
    constructor
    · rintro ⟨n,hn⟩
      exact ⟨-n,by simpa only [inv_zpow,zpow_neg] using hn⟩
    · rintro ⟨n,hn⟩
      exact ⟨-n,by simpa only [inv_zpow,zpow_neg,inv_inv] using hn⟩
  simp only [hPower]

private theorem simple_waist_conj (Γ : SurfaceGroup) (a : PSL2) (c : Deck Γ) :
    hasSimpleWaistTrace Γ ((c : PSL2)*a*(c : PSL2)⁻¹) ↔
      hasSimpleWaistTrace Γ a := by
  have forward (a : PSL2) (c : Deck Γ) (h : hasSimpleWaistTrace Γ a) :
      hasSimpleWaistTrace Γ ((c : PSL2)*a*(c : PSL2)⁻¹) := by
    intro b hb hCross
    let d : Deck Γ := c⁻¹ * ⟨b,hb⟩ * c
    let e := MulAut.conj (c : PSL2)
    have hd : e (d : PSL2) = b := by
      change (c : PSL2)*((c : PSL2)⁻¹*b*(c : PSL2))*(c : PSL2)⁻¹ = b
      group
    have hbAxis : b*((c : PSL2)*a*(c : PSL2)⁻¹)*b⁻¹ =
        (c : PSL2)*((d : PSL2)*a*(d : PSL2)⁻¹)*(c : PSL2)⁻¹ := by
      rw [←hd]
      change ((c : PSL2)*(d : PSL2)*(c : PSL2)⁻¹)*((c : PSL2)*a*(c : PSL2)⁻¹)*
        ((c : PSL2)*(d : PSL2)*(c : PSL2)⁻¹)⁻¹ = _
      group
    rw [hbAxis,axisSet_conjugate,axisSet_conjugate,←image_inter (MulAction.injective (c : PSL2))] at hCross
    obtain ⟨n,hn⟩ := h d.val d.property (Set.image_nonempty.mp hCross)
    exact ⟨n,hd.symm.trans (by rw [hn,map_zpow]; rfl)⟩
  refine ⟨fun h => ?_,forward a c⟩
  have hc := forward ((c : PSL2)*a*(c : PSL2)⁻¹) c⁻¹ h
  have he : ((c⁻¹ : Deck Γ) : PSL2)*((c : PSL2)*a*(c : PSL2)⁻¹)*
      ((c⁻¹ : Deck Γ) : PSL2)⁻¹ = a := by simp only [Subgroup.coe_inv]; group
  rwa [he] at hc

universe u v
variable {B : BorderedGeometry.{u,v}} {Γ : SurfaceGroup}
  (C : CoreCoordinateRealization B.surface Γ)

private theorem corePoint_injOn_iff_waist (a : PSLAxis Γ) :
    InjOn (markedAxisCorePoint a) (Ico 0 a.period) ↔ hasSimpleWaistTrace Γ (a.deck : PSL2) := by
  rw [hasSimpleWaistTrace_iff_proj_injective Γ _ a.deck.property a.axis a.isometry
    a.period a.period_pos a.translates]
  exact ⟨fun h _ hs _ ht he => h hs ht (Subtype.ext he),
    fun h _ hs _ ht he => h hs ht (congrArg Subtype.val he)⟩

private theorem simple_waist_of_relation (a b : PSLAxis Γ) (h : pslConjugateOrInverse a.deck b.deck) :
    hasSimpleWaistTrace Γ (a.deck : PSL2) ↔ hasSimpleWaistTrace Γ (b.deck : PSL2) := by
  obtain ⟨c,h | h⟩ := h
  · rw [h]
    exact (simple_waist_conj Γ (a.deck : PSL2) c).symm
  · rw [h]
    exact ((simple_waist_conj Γ (a.deck : PSL2)⁻¹ c).trans
      (simple_waist_inv Γ (a.deck : PSL2))).symm

/-- The physical simplicity test on a native primitive can be read from
any axis representing its marked unoriented class. -/
theorem CoreCoordinateRealization.marked_axis_class_simple_iff (a : PSLAxis Γ) :
    SimpleTrace B (B.curves.classOf (C.markedAxisEquiv a)) ↔
      hasSimpleWaistTrace Γ (a.deck : PSL2) := by
  let γ := B.curves.classOf (C.markedAxisEquiv a)
  let b := C.markedAxisEquiv.symm (B.curves.representative γ)
  have hClass : B.curves.classOf (C.markedAxisEquiv b) = γ :=
    (congrArg B.curves.classOf (C.markedAxisEquiv.apply_symm_apply _)).trans
      (B.curves.class_representative γ)
  have hRel := (C.marked_axis_class_eq_iff B.curves b a).mp hClass
  change SimpleTrace B γ ↔ _
  rw [CoreCoordinateRealization.native_simple_iff_marked B C γ]
  have hP := (C.marked_axis_class_length_trace B.curves b).1
  rw [hClass] at hP
  rw [hP]
  exact (corePoint_injOn_iff_waist b).trans (simple_waist_of_relation b a hRel)

/-- The full inherited boundary projects from the same marked frontier;
the native coordinates carry all choices of phase on that cuff. -/
theorem CoreCoordinateRealization.image_marked_core_boundary :
    C.point '' {p : CorePoint Γ | ∃ z ∈ frontier (coreDomain Γ.val.group),
      projection Γ z = p.val} = intrinsicBoundary B := by
  have hDomain : frontier B.surface.domain =
      (fun z : ℍ => C.coordinate • z) '' frontier (coreDomain Γ.val.group) := by
    rw [C.domain_eq]
    exact ((Homeomorph.smul C.coordinate).image_frontier _).symm
  rw [intrinsicBoundary,hDomain]
  apply Subset.antisymm
  · rintro _ ⟨p,⟨z,hz,hp⟩,rfl⟩
    have hCore := (coreDomain_closed Γ.val.group).closure_subset (frontier_subset_closure hz)
    have hPoint : (⟨projection Γ z,⟨z,hCore,rfl⟩⟩ : CorePoint Γ) = p := Subtype.ext hp
    exact ⟨C.coordinate • z,⟨z,hz,rfl⟩,(C.point_projection z hCore).symm.trans (congrArg C.point hPoint)⟩
  · rintro _ ⟨_,⟨z,hz,rfl⟩,rfl⟩
    have hCore := (coreDomain_closed Γ.val.group).closure_subset (frontier_subset_closure hz)
    exact ⟨⟨projection Γ z,⟨z,hCore,rfl⟩⟩,⟨z,hz,rfl⟩,C.point_projection z hCore⟩

end WP.V5.Local.BorderedSource
