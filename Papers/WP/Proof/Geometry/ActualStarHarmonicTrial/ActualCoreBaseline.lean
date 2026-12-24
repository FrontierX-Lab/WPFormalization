import Papers.WP.Proof.Geometry.ActualStarHarmonicTrial.EmbeddedCyclicHarmonicTrial
import Papers.WP.Proof.Geometry.ActualCutNegativeHalf.ActualNegativeFermiBoundary

/-! A vertex vector is evaluated on the ORIGINAL ambient cut-complement
component, before finite numbering or star contraction. This is a genuine
complex-linear ambient baseline; no continuity across the removed cut is
asserted. Local constancy is proved on each actual component image. -/

noncomputable section

open Set
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Stage1.FermiCollar

open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut GlobalFactory

variable (Gamma : Subgroup SL(2, ℝ)) (F : Finset (Classes.Primitive Gamma))

open Classical in
def actualCoreBaseline (a : Components Gamma F → ℂ) (x : OrbitSurface Gamma) : ℂ :=
  if h : x ∈ complement Gamma F then a (ConnectedComponents.mk ⟨x, h⟩) else 0

def actualCoreBaselineMap : (Components Gamma F → ℂ) →ₗ[ℂ] (OrbitSurface Gamma → ℂ) where
  toFun := actualCoreBaseline Gamma F
  map_add' a b := by
    classical
    funext x
    change actualCoreBaseline Gamma F (a + b) x =
      actualCoreBaseline Gamma F a x + actualCoreBaseline Gamma F b x
    by_cases hx : x ∈ complement Gamma F
    · simp only [actualCoreBaseline, dite_eq_left hx]
      rfl
    · simp [actualCoreBaseline, hx]
  map_smul' c a := by
    classical
    funext x
    change actualCoreBaseline Gamma F (c • a) x = c * actualCoreBaseline Gamma F a x
    by_cases hx : x ∈ complement Gamma F
    · simp only [actualCoreBaseline, dite_eq_left hx]
      rfl
    · simp [actualCoreBaseline, hx]

variable [DiscreteTopology Gamma] [IsCancelSMul Gamma ℍ]

theorem actualCoreBaseline_on_component (a : Components Gamma F → ℂ)
    (v : Components Gamma F) (x : OrbitSurface Gamma) (hx : x ∈ componentImage Gamma F v) :
    actualCoreBaseline Gamma F a x = a v := by
  have hp : x ∈ complement Gamma F := ambient_image_subset Gamma F _ hx
  have he := (componentImage_iff Gamma F v ⟨x, hp⟩).mp hx
  simp only [actualCoreBaseline, dite_eq_left hp, he]

theorem actualCoreBaseline_locally_constant (a : Components Gamma F → ℂ)
    (x : OrbitSurface Gamma) (hx : x ∈ complement Gamma F) :
    ∀ᶠ y in nhds x, actualCoreBaseline Gamma F a y =
      a (ConnectedComponents.mk (⟨x, hx⟩ : complement Gamma F)) := by
  let v : Components Gamma F := ConnectedComponents.mk ⟨x, hx⟩
  have hp : x ∈ componentImage Gamma F v := (componentImage_iff Gamma F v ⟨x, hx⟩).mpr rfl
  filter_upwards [(componentImage_open Gamma F v).mem_nhds hp] with y hy
  exact actualCoreBaseline_on_component Gamma F a v y hy

theorem actualCoreBaseline_continuousOn (a : Components Gamma F → ℂ) :
    ContinuousOn (actualCoreBaseline Gamma F a) (complement Gamma F) := by
  intro x hx
  exact (Filter.EventuallyEq.continuousAt
    (actualCoreBaseline_locally_constant Gamma F a x hx)).continuousWithinAt

omit [DiscreteTopology Gamma] [IsCancelSMul Gamma ℍ] in
theorem actualCoreBaseline_factory_point (a : Components Gamma F → ℂ)
    (z : ℍ) (hz : z ∈ cutOpen Gamma F) :
    actualCoreBaseline Gamma F a (OrbitSurface.projection Gamma z) =
      a (MarkedCut.factoryVertex Gamma F z hz) := by
  have hp : OrbitSurface.projection Gamma z ∈ complement Gamma F := hz
  simp only [actualCoreBaseline, dite_eq_left hp, MarkedCut.factoryVertex]


theorem factoryVertex_eq_catalog_vertex
    (hs : ∀ c ∈ F, InjOn (OrbitSurface.projection Gamma ∘ (Classes.representative Gamma c).axis)
      (Ico 0 (Classes.length Gamma c)))
    (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Gamma c) (Classes.trace Gamma d))
    (c : F) (s : Bool) (z : ℍ) (hz : z ∈ cutOpen Gamma F) (delta : Gamma)
    (hline : axisLift Gamma c.val delta ⊆ frontier (pieceDomain Gamma F z))
    (hside : cutLiftSide Gamma z c.val delta = s) :
    MarkedCut.factoryVertex Gamma F z hz =
      ((MarkedCut.globalSideEquiv Gamma F hs hd).symm (c, s)).1 := by
  let a := (MarkedCut.globalSideEquiv Gamma F hs hd).symm (c, s)
  let v := a.1
  let j := boundaryComponentLift Gamma F hs hd (lift Gamma F v) (lift_mem Gamma F v) a.2
  have hsig : (j.val.1, cutLiftSide Gamma (lift Gamma F v) j.val.1.val j.val.2) = (c, s) :=
    (MarkedCut.globalSideEquiv Gamma F hs hd).apply_symm_apply (c, s)
  have hclass : j.val.1 = c := congrArg Prod.fst hsig
  have hjline : axisLift Gamma c.val j.val.2 ⊆ frontier (pieceDomain Gamma F (lift Gamma F v)) :=
    hclass ▸ j.property
  have hjside : cutLiftSide Gamma (lift Gamma F v) c.val j.val.2 = s := by
    simpa only [hclass] using congrArg Prod.snd hsig
  have himage := same_side_ambient_image Gamma F hs hd z (lift Gamma F v) hz
    (lift_mem Gamma F v) c.val c.property delta j.val.2 hline hjline (hside.trans hjside.symm)
  have hp : OrbitSurface.projection Gamma z ∈ componentImage Gamma F v := by
    change OrbitSurface.projection Gamma z ∈ ambientComponentImage Gamma F (lift Gamma F v)
    rw [← himage]
    exact ⟨z, mem_cutComponent Gamma F z hz, rfl⟩
  exact (componentImage_iff Gamma F v ⟨_, hz⟩).mp hp


theorem actualCoreBaseline_Fermi_positive
    (hs : ∀ c ∈ F, InjOn (OrbitSurface.projection Gamma ∘ (Classes.representative Gamma c).axis)
      (Ico 0 (Classes.length Gamma c)))
    (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Gamma c) (Classes.trace Gamma d))
    (a : Components Gamma F → ℂ) (c : F) (R : ℝ) (hR : 0 < R)
    (hwidth : R ≤ Real.arsinh (1 / Real.sinh (Classes.length Gamma c.val / 2)))
    (p : ClassicalTargets.Plane) (hp : p.1 ∈ Ioo (0 : ℝ) R) :
    actualCoreBaseline Gamma F a
        (OrbitSurface.projection Gamma ((actualPrimitiveFermiChart Gamma c.val).symm p)) =
      a (((MarkedCut.globalSideEquiv Gamma F hs hd).symm (c, false)).1) := by
  let e := actualPrimitiveFermiChart Gamma c.val
  let z0 := e.symm (R / 2, 0)
  let z := e.symm p
  obtain ⟨hz0, hhalf⟩ := actual_positive_Fermi_half_cut_domain
    Gamma F hs hd c.val c.property R hR hwidth
  have hz : z ∈ cutOpen Gamma F := actual_class_collar_side_mem_cutOpen
    Gamma F hs hd c.val c.property p
      (by rw [abs_of_pos hp.1]; exact hp.2.trans_le hwidth) hp.1.ne'
  have hzC : z ∈ pieceDomain Gamma F z0 :=
    hhalf ⟨p, ⟨⟨hp.1.le, hp.2.le⟩, mem_univ _⟩, rfl⟩
  have hzU : z ∈ cutComponent Gamma F z0 := by
    rw [← pieceDomain_inter_cutOpen Gamma F z0 hz0]
    exact ⟨hzC, hz⟩
  have hC : pieceDomain Gamma F z0 = pieceDomain Gamma F z :=
    congrArg closure (cutComponent_eq_of_mem Gamma F z0 z hzU)
  have hline : axisLift Gamma c.val 1 ⊆ frontier (pieceDomain Gamma F z) := by
    rw [← hC]
    exact actual_positive_Fermi_one_lift_frontier Gamma F hs hd c.val c.property R hR hwidth
  have hr : (actualCutLiftFermiChart Gamma c.val 1 z).1 = p.1 := by
    simp only [actualCutLiftFermiChart_apply, Subgroup.coe_one, inv_one, one_smul]
    exact congrArg Prod.fst (e.apply_symm_apply p)
  have hside : cutLiftSide Gamma z c.val 1 = false := by
    unfold cutLiftSide
    apply decide_eq_false
    intro h
    have hn := (actual_cut_lift_radial_neg_iff Gamma c.val 1 z).mp h
    rw [hr] at hn
    exact hp.1.not_gt hn
  rw [actualCoreBaseline_factory_point Gamma F a z hz,
    factoryVertex_eq_catalog_vertex Gamma F hs hd c false z hz 1 hline hside]

theorem actualCoreBaseline_Fermi_negative
    (hs : ∀ c ∈ F, InjOn (OrbitSurface.projection Gamma ∘ (Classes.representative Gamma c).axis)
      (Ico 0 (Classes.length Gamma c)))
    (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Gamma c) (Classes.trace Gamma d))
    (a : Components Gamma F → ℂ) (c : F) (R : ℝ) (hR : 0 < R)
    (hwidth : R ≤ Real.arsinh (1 / Real.sinh (Classes.length Gamma c.val / 2)))
    (p : ClassicalTargets.Plane) (hp : p.1 ∈ Ioo (-R) (0 : ℝ)) :
    actualCoreBaseline Gamma F a
        (OrbitSurface.projection Gamma ((actualPrimitiveFermiChart Gamma c.val).symm p)) =
      a (((MarkedCut.globalSideEquiv Gamma F hs hd).symm (c, true)).1) := by
  let e := actualPrimitiveFermiChart Gamma c.val
  let z0 := e.symm (-R / 2, 0)
  let z := e.symm p
  obtain ⟨hz0, hhalf⟩ := actual_negative_Fermi_half_cut_domain
    Gamma F hs hd c.val c.property R hR hwidth
  have hz : z ∈ cutOpen Gamma F := actual_class_collar_side_mem_cutOpen
    Gamma F hs hd c.val c.property p
      (by rw [abs_of_neg hp.2]; exact (by linarith [hp.1] : -p.1 < R).trans_le hwidth) hp.2.ne
  have hzC : z ∈ pieceDomain Gamma F z0 :=
    hhalf ⟨p, ⟨⟨hp.1.le, hp.2.le⟩, mem_univ _⟩, rfl⟩
  have hzU : z ∈ cutComponent Gamma F z0 := by
    rw [← pieceDomain_inter_cutOpen Gamma F z0 hz0]
    exact ⟨hzC, hz⟩
  have hC : pieceDomain Gamma F z0 = pieceDomain Gamma F z :=
    congrArg closure (cutComponent_eq_of_mem Gamma F z0 z hzU)
  have hline : axisLift Gamma c.val 1 ⊆ frontier (pieceDomain Gamma F z) := by
    rw [← hC]
    exact actual_negative_Fermi_one_lift_frontier Gamma F hs hd c.val c.property R hR hwidth
  have hr : (actualCutLiftFermiChart Gamma c.val 1 z).1 = p.1 := by
    simp only [actualCutLiftFermiChart_apply, Subgroup.coe_one, inv_one, one_smul]
    exact congrArg Prod.fst (e.apply_symm_apply p)
  have hside : cutLiftSide Gamma z c.val 1 = true := by
    unfold cutLiftSide
    apply decide_eq_true
    apply (actual_cut_lift_radial_neg_iff Gamma c.val 1 z).mpr
    rw [hr]
    exact hp.2
  rw [actualCoreBaseline_factory_point Gamma F a z hz,
    factoryVertex_eq_catalog_vertex Gamma F hs hd c true z hz 1 hline hside]

end WP.V5.Stage1.FermiCollar
