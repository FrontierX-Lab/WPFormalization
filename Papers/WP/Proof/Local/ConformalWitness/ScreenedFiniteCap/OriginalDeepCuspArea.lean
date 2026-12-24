import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.CuspDepth
import Papers.WP.Proof.Geometry.ActualCuspClassAreaBoundary
import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.IntrinsicSideArea

/-! Area of the actual depth omission in the unit-horocycle convention
of (X.1), in the same native quotient as the cap screen. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

open Set MeasureTheory
open scoped Classical UpperHalfPlane MatrixGroups ENNReal Pointwise

namespace WP.V5.Local.ConformalWitness.ScreenedFiniteCap

open WP.V5.Local WP.V5.Local.Representation WP.V5.Stage1 WP.V5.Stage1.NativeQuotient
open WP.V5.Local.WordGraphBorel
open WP.V5.Task2.CriticalMoving.Joint WP.Geometry.HyperbolicCusps
open WP.Geometry.HyperbolicModel.Axial.AxisClassification

local notation "SLπ" => WP.Geometry.HyperbolicModel.OrbitSurface.projection
local notation "SLarea" => WP.Geometry.HyperbolicModel.OrbitSurface.area

variable (H : SurfaceGroup) (l : SL2Lift (Deck H))
local instance : DiscreteTopology l.group := CoherentLift.lift_discrete (Deck H) l
local instance : IsCancelSMul l.group ℍ := by
  let := CoherentLift.native_free_of_torsionFree (Deck H) H.property.2
  exact CoherentLift.lift_free (Deck H) l

/-- The literal area of the depth-omitted region is bounded by the sum
of the k original cusp-strip areas, each equal to exp(-t). -/
theorem original_unit_deep_cusp_area_le {k : ℕ} (β : Fin k ≃ ParabolicCuspClass l.group)
    (t : ℝ) (ht : Real.arsinh (Real.exp (-t) / 2) ≤ 1 / 4) :
    area H (projection H '' {x | groupDeepCusp H x t}) ≤
      ENNReal.ofReal ((k : ℝ) * Real.exp (-t)) := by
  obtain ⟨g,P,hClass,hFrame,hOcc⟩ := groupDeepCusp_iff_standard_horoballs H l
  let e := Real.arsinh (Real.exp (-t) / 2)
  have he : 0 < e := Real.arsinh_pos_iff.mpr (by positivity)
  have hWidth : 2 * Real.sinh e = Real.exp (-t) := by
    rw [show Real.sinh e = Real.exp (-t) / 2 from Real.sinh_arsinh _]
    ring
  have hReg (c : ParabolicCuspClass l.group) :
      SLπ l.group '' ((fun z : ℍ => P c • z) '' horoballStrip 1 (Real.exp t)) =
        cuspClassRegionAt l.group e c := by
    have h := projection_image_cuspPeriodStrip l.group (g c).val (P c) 1 e
      (by norm_num) he (hFrame c)
    unfold cuspPeriodStrip at h
    rw [abs_one,hWidth,one_div,Real.exp_neg,inv_inv] at h
    have hC : cuspClassRegionAt l.group e c = cuspRegion l.group e (g c).val :=
      (congrArg (cuspClassRegionAt l.group e) (hClass c)).symm.trans rfl
    rw [hC]
    exact h
  let F : Fin k → Set (WP.Geometry.HyperbolicModel.OrbitSurface l.group) :=
    fun i => cuspClassRegionAt l.group e (β i)
  have hSame : SLπ l.group '' {x | groupDeepCusp H x t} = ⋃ i, F i := by
    ext q
    obtain ⟨x,rfl⟩ := WP.Geometry.HyperbolicModel.OrbitSurface.projection_surjective l.group q
    constructor
    · rintro ⟨u,hu,hq⟩
      obtain ⟨c,hc⟩ := mem_iUnion.mp ((hOcc u t).mp hu)
      exact mem_iUnion.mpr ⟨β.symm c,by simpa only [F,Equiv.apply_symm_apply,←hq] using hReg c ▸ hc⟩
    · intro h
      obtain ⟨i,hi⟩ := mem_iUnion.mp h
      exact ⟨x,(hOcc x t).mpr (mem_iUnion.mpr ⟨β i,hReg (β i) ▸ hi⟩),rfl⟩
  let f := liftForward H l
  have hMP := WP.V5.Stage1.NativeQuotient.liftForward_measurePreserving H l
  have hMap : projection H '' {x | groupDeepCusp H x t} = f '' (⋃ i, F i) := by
    rw [←hSame,Set.image_image]
    rfl
  have hEmb : MeasurableEmbedding f := (liftHomeomorph H l).toMeasurableEquiv.measurableEmbedding
  have hf : Function.Injective f := (liftForward_bijective H l).injective
  rw [hMap,←hMP.map_eq,hEmb.map_apply,hf.preimage_image]
  calc
    SLarea l.group (⋃ i, F i) ≤ ∑' i, SLarea l.group (F i) := measure_iUnion_le F
    _ = ∑' _i : Fin k, ENNReal.ofReal (Real.exp (-t)) := by
      apply tsum_congr
      intro i
      rw [show F i = cuspClassRegionAt l.group e (β i) from rfl,
        area_cuspClassRegionAt _ _ he ht,hWidth]
    _ = _ := by
      rw [tsum_fintype,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
        ←ENNReal.ofReal_natCast,←ENNReal.ofReal_mul (Nat.cast_nonneg k)]

/-- The area omitted at depth t on the original ambient cap has exactly
the same bound as in the complete intrinsic quotient of its side group. -/
theorem original_waist_deep_cusp_area_le (p : WaistSideRoot)
    (lΓ : SL2Lift (Deck p.val.1.1)) (lK : SL2Lift (Deck (waistSideGroup p))) {k : ℕ}
    (β : Fin k ≃ ParabolicCuspClass lK.group)
    (t : ℝ) (ht : Real.arsinh (Real.exp (-t) / 2) ≤ 1 / 4) :
    area p.val.1.1 (projection p.val.1.1 '' {x ∈ waistLiftSide p | groupDeepCusp (waistSideGroup p) x t}) ≤
      ENNReal.ofReal ((k : ℝ) * Real.exp (-t)) := by
  let K := waistSideGroup p
  let W := waistLiftSide p
  let U := {x ∈ W | groupDeepCusp K x t}
  have hW : MeasurableSet W := measurableSet_waistLiftSide p
  let e (x : ℍ) : (SurfaceGroup × ℍ) × ℝ := ((K,x),t)
  have he : Measurable e := (measurable_const.prodMk measurable_id).prodMk measurable_const
  have hD : MeasurableSet {x | groupDeepCusp K x t} :=
    measurableSet_groupDeepCusp.preimage he
  obtain ⟨_,_,_,_,hOcc⟩ := groupDeepCusp_iff_standard_horoballs K lK
  have hInv (a : Deck K) ⦃x : ℍ⦄ (hx : x ∈ U) : (a : PSL2) • x ∈ U := by
    have hW' : (a : PSL2) • x ∈ W := by
      obtain ⟨d,hd,he⟩ : (a : PSL2) ∈ waistSideStabilizer p := a.property
      have hEqual : d • W = W := hd
      rw [←he,←hEqual]
      exact ⟨x,hx.1,rfl⟩
    let d := lK.equivalence.symm a
    have ha : (a : PSL2) • x = d • x := by
      have hLift := CoherentLift.lift_action (Deck K) lK d x
      rw [show lK.equivalence d = a from lK.equivalence.apply_symm_apply a] at hLift
      exact hLift
    refine ⟨hW',?_⟩
    apply (hOcc _ _).mpr
    rw [ha,WP.Geometry.HyperbolicModel.OrbitSurface.projection_smul]
    exact (hOcc _ _).mp hx.2
  change area p.val.1.1 (projection p.val.1.1 '' U) ≤ _
  rw [area_native_waist_subfibre_eq p lΓ U (hW.inter hD) inter_subset_left hInv]
  exact (measure_mono (image_mono inter_subset_right)).trans
    (original_unit_deep_cusp_area_le K lK β t ht)

end WP.V5.Local.ConformalWitness.ScreenedFiniteCap
