import Papers.WP.Proof.Local.ConformalWitness.CuspDiskFamily.FilledParabolicMonodromy
import Papers.WP.Proof.Geometry.ActualNativeCyclicMetric.ProperEndHyperbolic
import Papers.WP.Proof.Geometry.ActualNativeCuffFlux.AxisWaist
import Papers.WP.Proof.Geometry.SimpleAxisTranslations
import Papers.WP.Proof.Geometry.HyperbolicPrimitiveRoots

/-! The cyclic alternatives in the X.1 filled topology. A hyperbolic
cylinder has a simple waist and both of its actual sides have infinite area. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
open Set MeasureTheory Topology
open scoped UpperHalfPlane MatrixGroups ENNReal

namespace WP.V5.Local.ConformalWitness.CuspDiskFamily

open WP.Geometry.HyperbolicModel PrimitiveAxisBridge
open WP.Geometry.HyperbolicModel.Axial WP.Geometry.HyperbolicModel.Axial.Classification
open WP.Geometry.HyperbolicModel.Axial.CyclicCoordinates
open WP.Geometry.HyperbolicModel.Axial.PrimitiveRoots
open WP.Geometry.HyperbolicMargulis WP.V5.Stage1.CorePI1 WP.V5.Stage1.CuffFlux
open WP.V5.Stage1.CyclicMetric

/-- The exact deterministic finite-side property in the lifted original
surface, with simple waists interpreted on one full primitive period. -/
def HasFiniteWaistSide (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] : Prop :=
  ∀ c : Classes.Primitive Γ,
    InjOn (OrbitSurface.projection Γ ∘ (Classes.representative Γ c).axis)
      (Ico 0 (Classes.length Γ c)) →
    ∃ p ∉ Classes.trace Γ c,
      OrbitSurface.area Γ (connectedComponentIn (Classes.trace Γ c)ᶜ p) ≠ ⊤

private theorem finiteWaistSide_group_congr (G H : Subgroup SL(2, ℝ))
    [DiscreteTopology G] [IsCancelSMul G ℍ] [DiscreteTopology H] [IsCancelSMul H ℍ]
    (h : G = H) : HasFiniteWaistSide G ↔ HasFiniteWaistSide H := by
  cases h
  rfl

section HyperbolicCylinder

variable (A : SL(2, ℝ)) (hA : 2 < |Matrix.trace A.val|)
variable [DiscreteTopology (Subgroup.zpowers A)] [IsCancelSMul (Subgroup.zpowers A) ℍ]

local notation "G" => Subgroup.zpowers A
local notation "S" => OrbitSurface (Subgroup.zpowers A)
local notation "π" => OrbitSurface.projection (Subgroup.zpowers A)
local notation "L" => translationLength A

include hA in
/-- The original primitive class of the generator is simple and neither
component of its actual complement has finite hyperbolic area. -/
theorem not_finiteWaistSide_hyperbolic_cyclic
    (hPrim : ∀ (g : G) (m : ℕ), 2 ≤ m → g ^ m ≠ ⟨A, Subgroup.mem_zpowers A⟩) :
    ¬HasFiniteWaistSide G := by
  intro hFinite
  let a : G := ⟨A, Subgroup.mem_zpowers A⟩
  let u := primitiveAxis G a hA hPrim
  let c := Classes.classOf G u
  let e := quotientHomeomorph A hA
  have hRel := (Classes.class_eq_iff G u (Classes.representative G c)).mp
    (Classes.class_representative G c).symm
  have hSimple : InjOn (π ∘ (Classes.representative G c).axis) (Ico 0 (Classes.length G c)) := by
    apply FreeLoops.injOn_Ico_of_period_congruence _ _ (Classes.length_pos G c)
    apply FreeLoops.primitiveAxis_congruence_of_relation G u (Classes.representative G c) hRel
    intro s t hst
    obtain ⟨b, hb⟩ := (OrbitSurface.projection_eq_iff G (u.axis s) (u.axis t)).mp hst
    obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp b.property
    have hCoord := congrArg (fun z : ℍ => (coordinates A hA z).2) hb
    change (coordinates A hA ((b : SL(2, ℝ)) • hyperbolicAxis A hA s)).2 =
      (coordinates A hA (hyperbolicAxis A hA t)).2 at hCoord
    rw [← hn, coordinates_zpow, coordinates_actual_hyperbolicAxis,
      coordinates_actual_hyperbolicAxis] at hCoord
    exact ⟨n, hCoord.symm⟩
  have hTrace (p : S) : p ∈ Classes.trace G c ↔ (e p).1 = 0 := by
    obtain ⟨z, rfl⟩ := OrbitSurface.projection_surjective G p
    rw [show c = Classes.classOf G u from rfl, Classes.trace_classOf G u]
    constructor
    · rintro ⟨w, ⟨t, rfl⟩, ht⟩
      rw [← ht]
      change (coordinates A hA (hyperbolicAxis A hA t)).1 = 0
      rw [coordinates_actual_hyperbolicAxis]
    · intro hz
      change (coordinates A hA z).1 = 0 at hz
      let t := (coordinates A hA z).2
      have hzt : hyperbolicAxis A hA t = z := by
        apply (coordinates A hA).injective
        rw [coordinates_actual_hyperbolicAxis]
        exact Prod.ext hz.symm rfl
      exact ⟨u.axis t, mem_range_self t, congrArg π hzt⟩
  let : ConnectedSpace (AddCircle L) :=
    inferInstance
  obtain ⟨p, hp, hpFin⟩ := hFinite c hSimple
  have hP : (e p).1 ≠ 0 := fun h => hp ((hTrace p).mpr h)
  have hBound (I : Set ℝ) (hI : MeasurableSet I) (hVol : volume I = ⊤)
      (hPreI : IsPreconnected I) (hpI : (e p).1 ∈ I) (hnz : ∀ q ∈ I, q ≠ 0) : False := by
    let W := e ⁻¹' (I ×ˢ (univ : Set (AddCircle L)))
    have hW : W = e.symm '' (I ×ˢ (univ : Set (AddCircle L))) := (e.symm.image_eq_preimage_symm _).symm
    have hPre : IsPreconnected W := hW ▸ ((hPreI.prod isPreconnected_univ).image _
      e.symm.continuous.continuousOn)
    have hSub : W ⊆ (Classes.trace G c)ᶜ := fun q hq hqTrace => hnz _ hq.1 ((hTrace q).mp hqTrace)
    have hpW : p ∈ W := ⟨hpI, mem_univ _⟩
    have hWTop : OrbitSurface.area G W = ⊤ := by
      apply hyperbolic_cyclic_coordinate_area_top A hA I hI hVol
      rw [show e '' W = I ×ˢ (univ : Set (AddCircle L)) from
        Set.image_preimage_eq _ e.surjective]
    exact hpFin (top_le_iff.mp (hWTop ▸ measure_mono (hPre.subset_connectedComponentIn hpW hSub)))
  rcases lt_or_gt_of_ne hP with hpNeg | hpPos
  · exact hBound (Iio 0) measurableSet_Iio Real.volume_Iio isPreconnected_Iio hpNeg
      (fun _ h => ne_of_lt h)
  · exact hBound (Ioi 0) measurableSet_Ioi Real.volume_Ioi isPreconnected_Ioi hpPos
      (fun _ h => ne_of_gt h)

end HyperbolicCylinder

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

/-- A genuine cyclic original deck group satisfying X.1 cannot have a
hyperbolic generator, with the primitive root taken in that same group. -/
theorem cyclic_finiteWaistSide_generator_not_hyperbolic
    (A : SL(2, ℝ)) (hGen : Γ = Subgroup.zpowers A) (hSides : HasFiniteWaistSide Γ)
    (hA : 2 < |Matrix.trace A.val|) : False := by
  let a : Γ := ⟨A, hGen.symm ▸ Subgroup.mem_zpowers A⟩
  obtain ⟨d, m, _, hPrim, hD, hPow, _⟩ := exists_primitive_root Γ a hA
  let B := (d : SL(2, ℝ))
  let H := Subgroup.zpowers B
  have hGen' : Γ = H := by
    apply le_antisymm
    · rw [hGen]
      apply Subgroup.zpowers_le.mpr
      refine Subgroup.mem_zpowers_iff.mpr ⟨(m : ℤ), ?_⟩
      rw [zpow_natCast]
      exact (congrArg Subtype.val hPow).symm
    · exact Subgroup.zpowers_le.mpr d.property
  let : DiscreteTopology H := hGen' ▸ (inferInstance : DiscreteTopology Γ)
  let : IsCancelSMul H ℍ := hGen' ▸ (inferInstance : IsCancelSMul Γ ℍ)
  have hPrimH (g : H) (n : ℕ) (hn : 2 ≤ n) :
      g ^ n ≠ ⟨B, Subgroup.mem_zpowers B⟩ := by
    intro h
    let g' : Γ := ⟨g.val, hGen'.symm ▸ g.property⟩
    apply hPrim g' n hn
    apply Subtype.ext
    simpa only [Subgroup.coe_pow] using congrArg (fun p : H => p.val) h
  exact not_finiteWaistSide_hyperbolic_cyclic B hD hPrimH
    ((finiteWaistSide_group_congr Γ H hGen').mp hSides)

/-- A cyclic original deck group satisfying X.1 either is trivial or is
generated by a parabolic. All of its original based classes die upon filling. -/
theorem actual_cyclic_filled_fundamentalGroup_trivial
    (hCyclic : IsCyclic Γ) (hSides : HasFiniteWaistSide Γ) (z : ℍ)
    (q : FundamentalGroup (OrbitSurface Γ) (OrbitSurface.projection Γ z)) :
    FundamentalGroup.map (oldInclusion Γ) (OrbitSurface.projection Γ z) q = 1 := by
  obtain ⟨A, hGen⟩ := (Subgroup.isCyclic_iff_exists_zpowers_eq_top Γ).mp hCyclic
  have hA : A ∈ Γ := hGen ▸ Subgroup.mem_zpowers A
  let γ : Γ := ⟨A, hA⟩
  let E := Loops.fundamentalGroupEquiv Γ z
  have hγKill : FundamentalGroup.map (oldInclusion Γ) (OrbitSurface.projection Γ z)
      (E.symm (MulOpposite.op γ)) = 1 := by
    by_cases hγ : γ = 1
    · rw [hγ, MulOpposite.op_one, map_one, map_one]
    · rcases lt_or_eq_of_le (abs_trace_ge_two_of_mem Γ A hA) with hHyp | hPar
      · exact (cyclic_finiteWaistSide_generator_not_hyperbolic Γ A hGen.symm hSides hHyp).elim
      · exact parabolic_monodromy_trivial_after_filling Γ z γ hγ hPar.symm
  let v : Γ := (E q).unop
  have hv : v.val ∈ Subgroup.zpowers A := hGen.symm ▸ v.property
  obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp hv
  have he : v = γ ^ n := Subtype.ext (by simpa only [Subgroup.coe_zpow] using hn.symm)
  have hq : q = (E.symm (MulOpposite.op γ)) ^ n := by
    apply E.injective
    rw [map_zpow, MulEquiv.apply_symm_apply, ← MulOpposite.op_zpow, ← he]
    exact (MulOpposite.op_unop _).symm
  rw [hq, map_zpow, hγKill, one_zpow]

/-- The elementary topology branch of X.1. It uses the genuine whole filling
and the same original finite-side property as the nonelementary branch. -/
theorem actual_cyclic_filling_simplyConnected
    (hCyclic : IsCyclic Γ) (hSides : HasFiniteWaistSide Γ) :
    SimplyConnectedSpace (FilledPoint Γ) := by
  let : PathConnectedSpace (FilledPoint Γ) := filled_pathConnectedSpace Γ
  let z := UpperHalfPlane.I
  let p := OrbitSurface.projection Γ z
  let o := oldPoint Γ p
  have hOne (a : FundamentalGroup (FilledPoint Γ) o) : a = 1 := by
    obtain ⟨q, rfl⟩ := oldPoint_fundamentalGroup_surjective Γ p a
    exact actual_cyclic_filled_fundamentalGroup_trivial Γ hCyclic hSides z q
  let : Subsingleton (FundamentalGroup (FilledPoint Γ) o) :=
    ⟨fun a b => (hOne a).trans (hOne b).symm⟩
  apply simply_connected_iff_loops_nullhomotopic.mpr
  refine ⟨inferInstance, fun x γ => ?_⟩
  let : Subsingleton (FundamentalGroup (FilledPoint Γ) x) :=
    (FundamentalGroup.fundamentalGroupMulEquivOfPath
      (PathConnectedSpace.somePath x o)).toEquiv.subsingleton
  apply Path.Homotopic.Quotient.eq.mp
  exact @Subsingleton.elim (FundamentalGroup (FilledPoint Γ) x) inferInstance _ _

section Native
open WP.V5.Local WP.V5.Local.Representation WP.V5.Stage1
open WP.V5.Task2.CriticalMoving.Joint

local instance cyclicLiftDiscrete (G : SurfaceGroup) (l : SL2Lift (Deck G)) :
    DiscreteTopology l.group := CoherentLift.lift_discrete (Deck G) l

local instance cyclicLiftFree (G : SurfaceGroup) (l : SL2Lift (Deck G)) :
    IsCancelSMul l.group ℍ := by
  let := CoherentLift.native_free_of_torsionFree (Deck G) G.property.2
  exact CoherentLift.lift_free (Deck G) l

theorem actual_native_cyclic_filling_simplyConnected
    (G : SurfaceGroup) (l : SL2Lift (Deck G)) (hCyclic : IsCyclic (Deck G))
    (hSides : HasFiniteWaistSide l.group) :
    SimplyConnectedSpace (NativeFilledPoint G l) := by
  let : SimplyConnectedSpace (FilledPoint l.group) :=
    actual_cyclic_filling_simplyConnected l.group (l.equivalence.isCyclic.mpr hCyclic) hSides
  exact (filledLiftHomeomorph G l).symm.toHomotopyEquiv.simplyConnectedSpace

end Native

end WP.V5.Local.ConformalWitness.CuspDiskFamily
