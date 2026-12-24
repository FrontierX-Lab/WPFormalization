import Papers.WP.Proof.Local.BallBorel.ParabolicRootEvent
import Papers.WP.Proof.Local.Targets.OrientationDictionary
import Papers.WP.Proof.Local.DoublyPointedSurface.Countability
import Papers.WP.Proof.Local.ParabolicCut.Nonaxial
import Papers.WP.Proof.Local.FrameCosetBorel.States
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.Topology.MetricSpace.Completion

/-! The literal short-parabolic cusp event is a Borel event of the original
unframed measured class. The definition does not select a frame. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 0
open Set MeasureTheory Function TopologicalSpace
open scoped UpperHalfPlane MatrixGroups Topology
namespace WP.V5.Local.BallBorel
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.FN
open WP.V5.Local.Statements WP.V5.Local.BasedCarrier WP.V5.Local.CuspLabels WP.V5.MeasuredGeometry
open WP.External.HyperbolicPacking

private theorem deck_parabolic_iff_not_axial (Γ : SurfaceGroup) (a : PSL2)
    (ha : a ∈ Γ.val.group) (hne : a ≠ 1) : IsParabolicPSL a ↔ ¬ IsAxial a := by
  constructor
  · exact parabolic_not_axial
  · intro hax
    let g : Deck Γ := ⟨a,ha⟩
    have hg : g ≠ 1 := fun h => hne (congrArg Subtype.val h)
    obtain ⟨A,hA⟩ := QuotientGroup.mk_surjective a
    have ht : |Matrix.trace A.val| = 2 := by
      apply le_antisymm ?_ (ParabolicCut.nonidentity_trace_ge_two Γ g hg A hA)
      exact le_of_not_gt (fun h => hax (hA ▸ (isAxial_mk_iff A).mpr h))
    refine ⟨A,hA,?_,?_⟩
    · rintro ⟨r,hr⟩
      have hc : A ∈ Subgroup.center SL(2,ℝ) := by
        apply Subgroup.mem_center_iff.mpr
        intro b
        apply Subtype.ext
        simpa only [Matrix.SpecialLinearGroup.coe_mul,←hr] using
          (Matrix.scalar_commute (n := Fin 2) r (Commute.all r) b.val).symm.eq
      exact hne (hA ▸ (QuotientGroup.eq_one_iff _).mpr hc)
    · have hs : (Matrix.trace A.val)^2=4 := by nlinarith [sq_abs (Matrix.trace A.val)]
      simpa only [Matrix.discr_fin_two,A.property,mul_one] using sub_eq_zero.mpr hs

private theorem axial_iff_conj_mul (e : DeckIsometry) (a b : PSL2)
    (h : pslToIsometryHom a * e = e * pslToIsometryHom b) : IsAxial a ↔ IsAxial b := by
  have hc (z : ℍ) : a • e z = e (b • z) := congrArg (fun f : DeckIsometry => f z) h
  constructor
  · rintro ⟨ax,hax,P,hP,ht⟩
    refine ⟨e.symm ∘ ax,e.symm.isometry.comp hax,P,hP,fun t => ?_⟩
    apply e.injective
    change e (b • e.symm (ax t)) = e (e.symm (ax (t+P)))
    rw [←hc,e.apply_symm_apply,e.apply_symm_apply,ht]
  · rintro ⟨ax,hax,P,hP,ht⟩
    refine ⟨e ∘ ax,e.isometry.comp hax,P,hP,fun t => ?_⟩
    change a • e (ax t) = e (ax (t+P))
    rw [hc,ht]

private theorem event_iff_from_full_conjugacy (Γ Δ : SurfaceGroup) (R : ℝ)
    (h : FullyPointedlyConjugate Γ Δ) :
    Γ.val ∈ shortParabolicRootEvent R ↔ Δ.val ∈ shortParabolicRootEvent R := by
  obtain ⟨e,he,hG⟩ := h
  have hCommute (a b : PSL2)
      (hab : pslToIsometryHom a = e * pslToIsometryHom b * e⁻¹) :
      pslToIsometryHom a * e = e * pslToIsometryHom b := by rw [hab]; group
  have hDist (a b : PSL2) (hab : pslToIsometryHom a * e = e * pslToIsometryHom b) :
      dist UpperHalfPlane.I (a • UpperHalfPlane.I) = dist UpperHalfPlane.I (b • UpperHalfPlane.I) := by
    have hh := congrArg (fun f : DeckIsometry => f UpperHalfPlane.I) hab
    change a • e UpperHalfPlane.I = e (b • UpperHalfPlane.I) at hh
    rw [he] at hh
    exact (congrArg₂ dist he.symm hh).trans (e.isometry.dist_eq _ _)
  constructor
  · rintro ⟨a,ha,hPar,hPos,hSmall⟩
    have hMem : e⁻¹ * pslToIsometryHom a * e ∈ ((Deck Δ).map pslToIsometryHom) := by
      rw [←hG]
      apply Subgroup.mem_comap.mpr
      change e * (e⁻¹ * pslToIsometryHom a * e) * e⁻¹ ∈ (Deck Γ).map pslToIsometryHom
      rw [show e * (e⁻¹ * pslToIsometryHom a * e) * e⁻¹ = pslToIsometryHom a by group]
      exact Subgroup.mem_map_of_mem _ ha
    obtain ⟨b,hb,hbEq⟩ := Subgroup.mem_map.mp hMem
    have hEq : pslToIsometryHom a = e * pslToIsometryHom b * e⁻¹ := by rw [hbEq]; group
    have hd := hDist a b (hCommute a b hEq)
    have hPos' : 0<dist UpperHalfPlane.I (b • UpperHalfPlane.I) := hd ▸ hPos
    have hbne : b ≠ 1 := by intro h; simp [h] at hPos'
    exact ⟨b,hb,(deck_parabolic_iff_not_axial Δ b hb hbne).mpr
      (fun ha' => parabolic_not_axial hPar ((axial_iff_conj_mul e a b (hCommute a b hEq)).mpr ha')),
      hPos',hd ▸ hSmall⟩
  · rintro ⟨b,hb,hPar,hPos,hSmall⟩
    have hMem : pslToIsometryHom b ∈ (Deck Δ).map pslToIsometryHom := Subgroup.mem_map_of_mem _ hb
    rw [←hG,Subgroup.mem_comap] at hMem
    change e * pslToIsometryHom b * e⁻¹ ∈ (Deck Γ).map pslToIsometryHom at hMem
    obtain ⟨a,ha,hEq⟩ := Subgroup.mem_map.mp hMem
    have hd := hDist a b (hCommute a b hEq)
    have hPos' : 0<dist UpperHalfPlane.I (a • UpperHalfPlane.I) := hd.symm ▸ hPos
    have hane : a ≠ 1 := by intro h; simp [h] at hPos'
    exact ⟨a,ha,(deck_parabolic_iff_not_axial Γ a ha hane).mpr
      (fun hb' => parabolic_not_axial hPar ((axial_iff_conj_mul e a b (hCommute a b hEq)).mp hb')),
      hPos',hd.symm ▸ hSmall⟩

/-- The event that the root lies in the original cusp region specified
by a short nontrivial parabolic displacement. It is defined on the actual
unframed space of pointed measured hyperbolic surfaces. -/
def shortParabolicClassEvent (C : QuotientClassicalGeometry) (R : ℝ) : Set (HyperbolicClass C) :=
  hyperbolicQuotientClass C '' {Γ : SurfaceGroup | Γ.val ∈ shortParabolicRootEvent R}

theorem preimage_shortParabolicClassEvent (C : QuotientClassicalGeometry) (R : ℝ) :
    hyperbolicQuotientClass C ⁻¹' shortParabolicClassEvent C R =
      {Γ : SurfaceGroup | Γ.val ∈ shortParabolicRootEvent R} := by
  ext Γ
  constructor
  · rintro ⟨Δ,hΔ,he⟩
    have hconj := (quotientClass_eq_iff_full_conjugacy C Δ Γ).mp (congrArg Subtype.val he)
    exact (event_iff_from_full_conjugacy Δ Γ R hconj).mp hΔ
  · exact fun h => ⟨Γ,h,rfl⟩

/-- Analytic separation of the two disjoint images gives Borel descent in
the original unframed sigma algebra, including orientation reversal. -/
theorem measurableSet_shortParabolicClassEvent (C : QuotientClassicalGeometry) (R : ℝ) :
    MeasurableSet (shortParabolicClassEvent C R) := by
  obtain ⟨t,hBorel,hPolish⟩ := FrameCoset.actual_surfaceGroup_standardBorel.polish
  let : TopologicalSpace SurfaceGroup := t
  let : BorelSpace SurfaceGroup := hBorel
  let : PolishSpace SurfaceGroup := hPolish
  let : MetricSpace ProperGHP := CompactGlobal.properClassMetric
  let : SecondCountableTopology ProperGHP := DoubleSurface.properGHP_secondCountable
  let : SeparableSpace ProperGHP := inferInstance
  let Y := UniformSpace.Completion ProperGHP
  let : MetricSpace Y := inferInstanceAs (MetricSpace (UniformSpace.Completion ProperGHP))
  let : CompleteSpace Y := inferInstanceAs (CompleteSpace (UniformSpace.Completion ProperGHP))
  let : SeparableSpace Y := inferInstanceAs (SeparableSpace (UniformSpace.Completion ProperGHP))
  let : PolishSpace Y := inferInstance
  let : MeasurableSpace Y := borel Y
  let : BorelSpace Y := ⟨rfl⟩
  let q (Γ : SurfaceGroup) : Y := (quotientClass C Γ : Y)
  let S : Set SurfaceGroup := {Γ | Γ.val ∈ shortParabolicRootEvent R}
  have hS : MeasurableSet S := (measurableSet_shortParabolicRootEvent R).preimage measurable_subtype_coe
  have hq : Measurable q := (UniformSpace.Completion.continuous_coe ProperGHP).measurable.comp
    (measurable_quotientClass C)
  have hImage (A : Set SurfaceGroup) (hA : MeasurableSet A) : AnalyticSet (q '' A) := by
    let G : Set (SurfaceGroup × Y) := {p | p.1∈A ∧ q p.1=p.2}
    have hG : MeasurableSet G := (hA.preimage measurable_fst).inter
      (measurableSet_eq_fun (hq.comp measurable_fst) measurable_snd)
    have he : Prod.snd '' G = q '' A := by
      ext y
      constructor
      · rintro ⟨⟨Γ,z⟩,⟨hΓ,hz⟩,hzy⟩
        exact ⟨Γ,hΓ,hz.trans hzy⟩
      · rintro ⟨Γ,hΓ,hz⟩
        exact ⟨(Γ,q Γ),⟨hΓ,rfl⟩,hz⟩
    rw [←he]
    exact hG.analyticSet.image_of_continuousOn continuous_snd.continuousOn
  have hDisj : Disjoint (q '' S) (q '' Sᶜ) := by
    apply Set.disjoint_left.mpr
    rintro _ ⟨Γ,hΓ,rfl⟩ ⟨Δ,hΔ,hEq⟩
    have he := UniformSpace.Completion.coe_injective ProperGHP hEq
    have hconj := (quotientClass_eq_iff_full_conjugacy C Δ Γ).mp he
    exact hΔ ((event_iff_from_full_conjugacy Δ Γ R hconj).mpr hΓ)
  obtain ⟨U,hSU,hUC,hU⟩ := (hImage S hS).measurablySeparable (hImage Sᶜ hS.compl) hDisj
  let f (x : HyperbolicClass C) : Y := (x.val : Y)
  have hf : Measurable f := (UniformSpace.Completion.continuous_coe ProperGHP).measurable.comp measurable_subtype_coe
  have he : shortParabolicClassEvent C R = f ⁻¹' U := by
    ext x
    constructor
    · rintro ⟨Γ,hΓ,rfl⟩
      exact hSU ⟨Γ,hΓ,rfl⟩
    · intro hx
      obtain ⟨Γ,hΓ⟩ := x.property
      have he' : hyperbolicQuotientClass C Γ=x := Subtype.ext hΓ
      refine ⟨Γ,?_,he'⟩
      by_contra hs
      exact Set.disjoint_left.mp hUC (show f x ∈ q '' Sᶜ from
        ⟨Γ,hs,congrArg (fun x : ProperGHP => (x : Y)) hΓ⟩) hx
  rw [he]
  exact hU.preimage hf

/-- Original cusp event probabilities agree before and after forgetting the
frame, on the same law and with no restriction on the measured root. -/
theorem unframedQuotientLaw_shortParabolicClassEvent (C : QuotientClassicalGeometry)
    (η : Measure SurfaceGroup) (R : ℝ) :
    unframedQuotientLaw C η (shortParabolicClassEvent C R) =
      η {Γ | Γ.val ∈ shortParabolicRootEvent R} := by
  rw [unframedQuotientLaw,Measure.map_apply (measurable_hyperbolicQuotientClass C)
    (measurableSet_shortParabolicClassEvent C R),preimage_shortParabolicClassEvent]

end WP.V5.Local.BallBorel
