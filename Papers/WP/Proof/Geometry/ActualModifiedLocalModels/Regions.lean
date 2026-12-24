import Papers.WP.Proof.Geometry.ActualFilledCurvature.Atlas

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
namespace WP.V5.Spectral.ModifiedLocalModels
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicMargulis
open WP.V5.Local.ConformalWitness.CuspDiskFamily WP.V5.Local.ConformalWitness.FilledComplex
open WP.V5.Spectral.UniformCusps WP.V5.Spectral.CuspAngularNorm WP.V5.Spectral.CuspRelative
open WP.V5.Spectral.SourceCuspFilling WP.V5.Spectral.ShortCollarSelection WP.V5.Spectral.ModifiedArea
open WP.Geometry.HyperbolicModel.PrimitiveAxisBridge
open Axial Axial.Classification FreeLoops Set Filter
open scoped UpperHalfPlane MatrixGroups _root_.Topology

lemma normInnerCut_lt_stock : normInnerCut<fillCut := by
  change Real.arsinh (Real.sinh (1/8:ℝ)/2) < (1/8:ℝ)
  calc
    _ < Real.arsinh (Real.sinh (1/8:ℝ)) := by
      apply Real.arsinh_lt_arsinh.mpr
      have h := Real.sinh_pos_iff.mpr (by norm_num : (0:ℝ)<1/8)
      linarith
    _ = _ := Real.arsinh_sinh _

variable {Gamma : SurfaceGroup} {n : ℕ} (C : LabelledCuspGeometry Gamma n)
local instance : DiscreteTopology C.lift.group := C.discrete
local instance : IsCancelSMul C.lift.group ℍ := C.free

/-- The complete closed modified cusp support lies strictly INSIDE the
ORIGINAL stock center chart, using the actual generator/class dictionary. -/
lemma closed_cap_inside_stock (j : Fin C.atlas.count) :
    closure (cuspRegion C.lift.group normInnerCut (C.atlas.generator j)) ⊆
      oldPoint C.lift.group ⁻¹' (centerFilledChart C.lift.group (sourceCuspEquiv C j)).source := by
  intro q hq
  rw [cuspRegion,closure_cuspRegion C.lift.group (C.atlas.generator j) (C.atlas.scaling j)
    1 (generator_signed_frame C j) one_ne_zero normInnerCut normInnerCut_pos] at hq
  obtain ⟨z,hz,rfl⟩ := hq
  rw [mem_preimage,oldPoint_mem_center_source_iff,range_classDiskMap,sourceCuspEquiv_region]
  refine ⟨z,?_,rfl⟩
  change dist z ((C.atlas.generator j:SL(2,ℝ)) • z)<2*fillCut
  exact lt_of_le_of_lt hz (by nlinarith [normInnerCut_lt_stock])

lemma capFactor_eventually_one_off_stock (q : OrbitSurface C.lift.group)
    (hq : ∀j : Fin C.atlas.count,oldPoint C.lift.group q∉
      (centerFilledChart C.lift.group (sourceCuspEquiv C j)).source) :
    capFactor C =ᶠ[𝓝 q] (fun _ => 1) := by
  have hN : ∀ᶠp in 𝓝 q,∀j : Fin C.atlas.count,relativeFactor C j p=1 := by
    rw [eventually_all]
    intro j
    exact relativeFactor_eventually_one_off_inner C j q (fun h => hq j (closed_cap_inside_stock C j h))
  filter_upwards [hN] with p hp
  simp only [capFactor,hp,sub_self,Finset.sum_const_zero,add_zero]

/-- Genuine finite disjoint collar support gives the single local factor
near every point of the inner compact buffer, not just at that point. -/
lemma collarFactor_eventually_single (c : Classes.Primitive C.lift.group)
    (hc : c∈sourceShortClasses C) (q : OrbitSurface C.lift.group)
    (hq : q∈RelativeCollar.innerRegion C c) :
    GlobalCollarFactor.globalFactor C =ᶠ[𝓝 q] RelativeCollar.relativeFactor C c := by
  classical
  have hN : ∀ᶠp in 𝓝 q,∀d∈(sourceShortClasses C).erase c,RelativeCollar.relativeFactor C d p=1 := by
    rw [eventually_all_finset]
    intro d hd
    obtain ⟨hdc,hd⟩ := Finset.mem_erase.mp hd
    apply RelativeCollar.relativeFactor_eventually_one_off_inner C d
      ((mem_allShortClasses C.lift.group (source_actual_area_finite C) d).mp hd) q
    intro hqd
    have hdis := all_short_buffers_pairwise_disjoint C.lift.group (source_actual_area_finite C)
      c d hc hd hdc.symm
    exact disjoint_left.mp hdis (RelativeCollar.inner_subset_buffer C c hq)
      (RelativeCollar.inner_subset_buffer C d hqd)
  filter_upwards [hN] with p hp
  have hs : ∑d∈sourceShortClasses C,(RelativeCollar.relativeFactor C d p-1) =
      RelativeCollar.relativeFactor C c p-1 := by
    apply Finset.sum_eq_single c
    · intro d hd hdc
      rw [hp d (Finset.mem_erase.mpr ⟨hdc,hd⟩),sub_self]
    · exact fun h => False.elim (h hc)
  rw [GlobalCollarFactor.globalFactor,hs]
  ring

lemma collarFactor_eventually_one_off_inner (q : OrbitSurface C.lift.group)
    (hq : ∀c∈sourceShortClasses C,q∉RelativeCollar.innerRegion C c) :
    GlobalCollarFactor.globalFactor C =ᶠ[𝓝 q] (fun _ => 1) := by
  have hN : ∀ᶠp in 𝓝 q,∀c∈sourceShortClasses C,RelativeCollar.relativeFactor C c p=1 := by
    rw [eventually_all_finset]
    intro c hc
    exact RelativeCollar.relativeFactor_eventually_one_off_inner C c
      ((mem_allShortClasses C.lift.group (source_actual_area_finite C) c).mp hc) q (hq c hc)
  filter_upwards [hN] with p hp
  unfold GlobalCollarFactor.globalFactor
  have hs : ∑c∈sourceShortClasses C,(RelativeCollar.relativeFactor C c p-1)=0 := by
    apply Finset.sum_eq_zero
    intro c hc
    rw [hp c hc,sub_self]
  rw [hs,add_zero]
end WP.V5.Spectral.ModifiedLocalModels
