import Papers.WP.Proof.Local.ConformalWitness.CuspDiskFamily.NativePointArea
import Papers.WP.Proof.Topology.FiniteGraph.LocalPathGeneration
import Papers.WP.Proof.Geometry.ActualCorePI1.HomotopyMaps
import Math.Topology.FiniteGraph.SubsetPathHomotopy
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
import Mathlib.Analysis.Normed.Module.Connected

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 500000
open Set Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Local.ConformalWitness.CuspDiskFamily

open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicModel
open WP.Geometry.HyperbolicModel.Axial.CyclicCoordinates
open WP.V5.Local.ConformalWitness.CuspPuncturedDisk
open WP.Topology.LocalPathGeneration WP.Topology.SubsetPathHomotopy

private theorem puncturedDisk_pathConnectedSpace (r : ℝ) (hr : 0 < r) :
    PathConnectedSpace (PuncturedDisk r) := by
  let e : ℂ ≃ₜ Metric.ball (0 : ℂ) 1 := Homeomorph.unitBall
  let f : ℂ → ℂ := fun z => (r : ℂ) * (e z).val
  have hrC : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have hf : Continuous f := continuous_const.mul (continuous_subtype_val.comp e.continuous)
  have hfInj : Function.Injective f := fun _ _ h =>
    e.injective (Subtype.ext (mul_left_cancel₀ hrC h))
  let S := f ⁻¹' {(0 : ℂ)}
  have hConn : IsPathConnected Sᶜ :=
    ((finite_singleton (0 : ℂ)).countable.preimage hfInj).isPathConnected_compl_of_one_lt_rank
      (by rw [Complex.rank_real_complex]; norm_num)
  let : PathConnectedSpace ↥(Sᶜ) := isPathConnected_iff_pathConnectedSpace.mp hConn
  have hMem (z : ↥(Sᶜ)) : f z.val ≠ 0 ∧ ‖f z.val‖ < r := by
    refine ⟨z.property, ?_⟩
    have hUnit : ‖(e z.val).val‖ < 1 := by
      simpa only [Metric.mem_ball, dist_zero_right] using (e z.val).property
    change ‖(r : ℂ) * (e z.val).val‖ < r
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
    exact mul_lt_of_lt_one_right hr hUnit
  let g : ↥(Sᶜ) → PuncturedDisk r := fun z => ⟨f z.val, hMem z⟩
  have hg : Continuous g := (hf.comp continuous_subtype_val).subtype_mk hMem
  refine (show Function.Surjective g from ?_).pathConnectedSpace hg
  intro w
  let b : Metric.ball (0 : ℂ) 1 := ⟨w.val / (r : ℂ), by
    rw [Metric.mem_ball, dist_zero_right, norm_div, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hr, div_lt_one hr]
    exact w.property.2⟩
  have hfw : f (e.symm b) = w.val := by
    simp only [f, Homeomorph.apply_symm_apply]
    change (r : ℂ) * (w.val / (r : ℂ)) = w.val
    field_simp
  refine ⟨⟨e.symm b, ?_⟩, Subtype.ext hfw⟩
  change f (e.symm b) ≠ 0
  rw [hfw]
  exact w.property.1

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

def oldInclusion : C(OrbitSurface Γ, FilledPoint Γ) :=
  ⟨oldPoint Γ, continuous_oldPoint Γ⟩

private theorem trans_range_subset {X : Type*} [TopologicalSpace X] {a b c : X}
    {p : Path a b} {q : Path b c} {S : Set X}
    (hp : range p ⊆ S) (hq : range q ⊆ S) : range (p.trans q) ⊆ S := by
  rintro _ ⟨t, rfl⟩
  rw [Path.trans_apply]
  split
  · exact hp (mem_range_self _)
  · exact hq (mem_range_self _)

private theorem closeClass_map_of_replacement {A X : Type*} [TopologicalSpace A] [TopologicalSpace X]
    (f : C(A, X)) {x : A} (Q : ∀ y : A, Path x y) (reference : X → A)
    (tail : ∀ y, Path (f (reference y)) y) {a b : X} (p : Path a b)
    (d : Path (reference a) (reference b))
    (hd : p.Homotopic (((tail a).symm.trans (d.map f.continuous)).trans (tail b))) :
    closeClass (fun y => ((Q (reference y)).map f.continuous).trans (tail y))
      (Path.Homotopic.Quotient.mk p) ∈ (FundamentalGroup.map f x).range := by
  refine ⟨Path.Homotopic.Quotient.mk
    (((Q (reference a)).trans d).trans (Q (reference b)).symm), ?_⟩
  rw [Path.Homotopic.Quotient.eq.mpr hd]
  change Path.Homotopic.Quotient.mk
      ((((Q (reference a)).trans d).trans (Q (reference b)).symm).map f.continuous) = _
  simp only [Path.map_trans, ← Path.map_symm, closeClass, Path.Homotopic.Quotient.mk_trans,
    Path.Homotopic.Quotient.mk_symm, Path.Homotopic.Quotient.trans_assoc]
  have hs : ((Path.Homotopic.Quotient.mk ((Q (reference b)).map f.continuous)).trans
      (Path.Homotopic.Quotient.mk (tail b))).symm =
      (Path.Homotopic.Quotient.mk (tail b)).symm.trans
        (Path.Homotopic.Quotient.mk ((Q (reference b)).map f.continuous)).symm := by
    rw [← Path.Homotopic.Quotient.mk_trans]
    simp only [← Path.Homotopic.Quotient.mk_symm, Path.trans_symm]
    exact Path.Homotopic.Quotient.mk_trans _ _
  rw [hs]
  rw [← Path.Homotopic.Quotient.trans_assoc (Path.Homotopic.Quotient.mk (tail b)),
    Path.Homotopic.Quotient.trans_symm, Path.Homotopic.Quotient.refl_trans,
    ← Path.Homotopic.Quotient.trans_assoc (Path.Homotopic.Quotient.mk (tail a)),
    Path.Homotopic.Quotient.trans_symm, Path.Homotopic.Quotient.refl_trans]

private def unfillPath {a b : OrbitSurface Γ} (p : Path (oldPoint Γ a) (oldPoint Γ b))
    (hp : range p ⊆ range (oldPoint Γ)) : Path a b := by
  let E := (oldPoint_isOpenEmbedding Γ).isEmbedding.toHomeomorph
  exact ((liftPath p hp).map E.symm.continuous).cast
    (E.symm_apply_apply a).symm (E.symm_apply_apply b).symm

private theorem unfillPath_map {a b : OrbitSurface Γ}
    (p : Path (oldPoint Γ a) (oldPoint Γ b)) (hp : range p ⊆ range (oldPoint Γ)) :
    (unfillPath Γ p hp).map (continuous_oldPoint Γ) = p := by
  ext t
  exact congrArg Subtype.val
    ((oldPoint_isOpenEmbedding Γ).isEmbedding.toHomeomorph.apply_symm_apply
      ⟨p t, hp (mem_range_self t)⟩)

private theorem path_homotopic_refl_padding {X : Type*} [TopologicalSpace X]
    {a b : X} (p : Path a b) : p.Homotopic (((Path.refl a).symm.trans p).trans (Path.refl b)) := by
  apply Path.Homotopic.Quotient.eq.mp
  simp

private theorem fillDiskContractible : ContractibleSpace FillDisk :=
  (show Convex ℝ {z : ℂ | ‖z‖ < fillRadius} from by
    simpa only [Metric.ball, dist_zero_right] using convex_ball (0 : ℂ) fillRadius).contractibleSpace
    ⟨0, by simpa only [mem_ofPred_eq, norm_zero] using cuspDiskRadius_pos fillCut⟩

/-- A full actual cusp chart, including its added center, is contractible. -/
theorem filledCenterChart_contractible (c : ParabolicCuspClass Γ) :
    ContractibleSpace (range (centerChart Γ c)) := by
  let : ContractibleSpace FillDisk := fillDiskContractible
  exact ((centerChart_isOpenEmbedding Γ c).isEmbedding.toHomeomorph).symm.contractibleSpace

private def filledPunctureReference : PuncturedDisk fillRadius :=
  ⟨((fillRadius / 2 : ℝ) : ℂ), by
    have hs : 0 < fillRadius / 2 := half_pos (cuspDiskRadius_pos fillCut)
    refine ⟨by exact_mod_cast hs.ne', ?_⟩
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs]
    linarith⟩

private def centerReferencePath (c : ParabolicCuspClass Γ) :
    Path (oldPoint Γ (classDiskMap Γ fillCut fillCut_pos c filledPunctureReference))
      (newPoint Γ c) := by
  let : ContractibleSpace FillDisk := fillDiskContractible
  let origin : FillDisk := ⟨0, by simpa only [norm_zero] using cuspDiskRadius_pos fillCut⟩
  exact ((PathConnectedSpace.somePath (punctureInclusion filledPunctureReference) origin).map
    (continuous_centerChart Γ c)).cast (centerChart_puncture Γ c _).symm
    (by simp [centerChart, origin])

private theorem centerReferencePath_range (c : ParabolicCuspClass Γ) :
    range (centerReferencePath Γ c) ⊆ range (centerChart Γ c) := by
  rintro _ ⟨t, rfl⟩
  simp only [centerReferencePath, Path.cast_coe]
  exact ⟨_, rfl⟩

theorem filled_pathConnectedSpace : PathConnectedSpace (FilledPoint Γ) := by
  let : PathConnectedSpace ℍ := planeCoordinates.symm.pathConnectedSpace
  let : PathConnectedSpace (OrbitSurface Γ) :=
    (OrbitSurface.projection_surjective Γ).pathConnectedSpace (OrbitSurface.continuous_projection Γ)
  let o := OrbitSurface.projection Γ UpperHalfPlane.I
  have hJoin (p : FilledPoint Γ) : Joined (oldPoint Γ o) p := by
    cases p with
    | inl x =>
        exact ⟨(PathConnectedSpace.somePath o x).map (continuous_oldPoint Γ)⟩
    | inr c =>
        let v := classDiskMap Γ fillCut fillCut_pos c filledPunctureReference
        exact ⟨((PathConnectedSpace.somePath o v).map (continuous_oldPoint Γ)).trans
          (centerReferencePath Γ c)⟩
  exact ⟨⟨oldPoint Γ o⟩, fun a b => (hJoin a).symm.trans (hJoin b)⟩

/-- Every based loop on the actual cusp filling can be moved into the old
surface. The homotopy is relative to the basepoint and may pass through cusp centers. -/
theorem oldPoint_fundamentalGroup_surjective (x : OrbitSurface Γ) :
    Function.Surjective (FundamentalGroup.map (oldInclusion Γ) x) := by
  let : PathConnectedSpace ℍ := planeCoordinates.symm.pathConnectedSpace
  let : PathConnectedSpace (OrbitSurface Γ) :=
    (OrbitSurface.projection_surjective Γ).pathConnectedSpace (OrbitSurface.continuous_projection Γ)
  let : PathConnectedSpace (PuncturedDisk fillRadius) :=
    puncturedDisk_pathConnectedSpace _ (cuspDiskRadius_pos fillCut)
  let start := filledPunctureReference
  let v (c : ParabolicCuspClass Γ) : OrbitSurface Γ :=
    classDiskMap Γ fillCut fillCut_pos c start
  let reference : FilledPoint Γ → OrbitSurface Γ := Sum.elim id v
  let L (c : ParabolicCuspClass Γ) := centerReferencePath Γ c
  let tail (y : FilledPoint Γ) : Path (oldInclusion Γ (reference y)) y :=
    match y with
    | .inl a => Path.refl (oldPoint Γ a)
    | .inr c => L c
  let U : Option (ParabolicCuspClass Γ) → Set (FilledPoint Γ) :=
    fun i => i.elim (range (oldPoint Γ)) (fun c => range (centerChart Γ c))
  have hU : ∀ i, IsOpen (U i) := by
    rintro (_ | c)
    · exact (oldPoint_isOpenEmbedding Γ).isOpen_range
    · exact (centerChart_isOpenEmbedding Γ c).isOpen_range
  have hCover : ⋃ i, U i = univ := by
    apply eq_univ_of_forall
    rintro (a | c)
    · exact mem_iUnion.mpr ⟨none, a, rfl⟩
    · exact mem_iUnion.mpr ⟨some c, (newPoint_mem_center_range Γ c c).mpr rfl⟩
  let Q (y : OrbitSurface Γ) : Path x y := PathConnectedSpace.somePath x y
  apply MonoidHom.range_eq_top.mp
  apply subgroup_eq_top_of_open_cover U hU hCover
    (fun y => ((Q (reference y)).map (oldInclusion Γ).continuous).trans (tail y))
  intro i a b p hp
  cases i with
  | none =>
      obtain ⟨a₀, rfl⟩ := hp ⟨0, p.source⟩
      obtain ⟨b₀, rfl⟩ := hp ⟨1, p.target⟩
      apply closeClass_map_of_replacement (oldInclusion Γ) Q reference tail p (unfillPath Γ p hp)
      change p.Homotopic (((Path.refl (oldPoint Γ a₀)).symm.trans
        ((unfillPath Γ p hp).map (continuous_oldPoint Γ))).trans (Path.refl (oldPoint Γ b₀)))
      rw [unfillPath_map Γ p hp]
      exact path_homotopic_refl_padding p
  | some c =>
      have hAnchors (y : FilledPoint Γ) (hy : y ∈ U (some c)) :
          (∃ w : PuncturedDisk fillRadius,
            classDiskMap Γ fillCut fillCut_pos c w = reference y) ∧
          range (tail y) ⊆ U (some c) := by
        cases y with
        | inl z =>
            have hmem : z ∈ oldPoint Γ ⁻¹' (centerChart Γ c '' univ) := by
              rw [Set.image_univ]
              exact hy
            rw [oldPoint_preimage_center_image] at hmem
            obtain ⟨w, _, hw⟩ := hmem
            refine ⟨⟨w, hw⟩, ?_⟩
            rintro _ ⟨t, rfl⟩
            exact hy
        | inr d =>
            have he : d = c := (newPoint_mem_center_range Γ d c).mp hy
            subst d
            exact ⟨⟨start, rfl⟩, centerReferencePath_range Γ c⟩
      obtain ⟨⟨r, hr⟩, ha⟩ := hAnchors a (hp ⟨0, p.source⟩)
      obtain ⟨⟨s, hs⟩, hb⟩ := hAnchors b (hp ⟨1, p.target⟩)
      let d : Path (reference a) (reference b) :=
        ((PathConnectedSpace.somePath r s).map
          (classDiskMap Γ fillCut fillCut_pos c).continuous).cast hr.symm hs.symm
      let Su : Set (FilledPoint Γ) := range (centerChart Γ c)
      let : ContractibleSpace Su := filledCenterChart_contractible Γ c
      let : SimplyConnectedSpace Su := SimplyConnectedSpace.ofContractible Su
      apply closeClass_map_of_replacement (oldInclusion Γ) Q reference tail p d
      apply homotopic_of_range_subset (S := Su) _ _ hp
      apply trans_range_subset (trans_range_subset ?_ ?_) hb
      · rintro _ ⟨t, rfl⟩
        exact ha (mem_range_self (unitInterval.symm t))
      · rintro _ ⟨t, rfl⟩
        exact ⟨punctureInclusion _, centerChart_puncture Γ c _⟩

section Native

open WP.V5.Local WP.V5.Local.Representation WP.V5.Stage1
open WP.V5.Task2.CriticalMoving.Joint WP.V5.Stage1.CorePI1

local instance fundamentalGroupLiftDiscrete (G : SurfaceGroup) (l : SL2Lift (Deck G)) :
    DiscreteTopology l.group := CoherentLift.lift_discrete (Deck G) l

local instance fundamentalGroupLiftFree (G : SurfaceGroup) (l : SL2Lift (Deck G)) : IsCancelSMul l.group ℍ := by
  let := CoherentLift.native_free_of_torsionFree (Deck G) G.property.2
  exact CoherentLift.lift_free (Deck G) l

variable (G : SurfaceGroup) (l : SL2Lift (Deck G))

def nativeFilledInclusion : C(WP.V5.Local.Representation.OrbitSurface G, NativeFilledPoint G l) :=
  ⟨nativeOldPoint G l, (nativeOldPoint_isOpenEmbedding G l).continuous⟩

/-- Surjectivity for the literal original PSL surface and its cusp filling. -/
theorem nativeOldPoint_fundamentalGroup_surjective
    (x : WP.V5.Local.Representation.OrbitSurface G) :
    Function.Surjective (FundamentalGroup.map (nativeFilledInclusion G l) x) := by
  let e := liftHomeomorph G l
  let E := filledLiftHomeomorph G l
  let ec : C(WP.Geometry.HyperbolicModel.OrbitSurface l.group,
      WP.V5.Local.Representation.OrbitSurface G) := ⟨e, e.continuous⟩
  let Ec : C(FilledPoint l.group, NativeFilledPoint G l) := ⟨E, E.continuous⟩
  let i := oldInclusion l.group
  let j := nativeFilledInclusion G l
  obtain ⟨y, rfl⟩ := e.surjective x
  intro b
  obtain ⟨b', hb'⟩ := (pi1_map_homeomorph_bijective E (i y)).2 b
  obtain ⟨a, ha⟩ := oldPoint_fundamentalGroup_surjective l.group y b'
  refine ⟨FundamentalGroup.map ec y a, ?_⟩
  change ((FundamentalGroup.map j (ec y)).comp (FundamentalGroup.map ec y)) a = b
  rw [← pi1_map_comp ec j]
  change (FundamentalGroup.map (Ec.comp i) y) a = b
  rw [pi1_map_comp i Ec, MonoidHom.comp_apply, ha]
  exact hb'

/-- It is enough to kill the old surface's based classes at a single original
point. Surjectivity above already removed the added points from the loops. -/
theorem nativeFilled_simplyConnected_of_old_classes_zero
    (x : WP.V5.Local.Representation.OrbitSurface G)
    (hZero : ∀ q : FundamentalGroup (WP.V5.Local.Representation.OrbitSurface G) x,
      FundamentalGroup.map (nativeFilledInclusion G l) x q = 1) :
    SimplyConnectedSpace (NativeFilledPoint G l) := by
  let : PathConnectedSpace (FilledPoint l.group) := filled_pathConnectedSpace l.group
  let : PathConnectedSpace (NativeFilledPoint G l) := (filledLiftHomeomorph G l).pathConnectedSpace
  let o := nativeOldPoint G l x
  have hBase (q : FundamentalGroup (NativeFilledPoint G l) o) : q = 1 := by
    obtain ⟨q₀, rfl⟩ := nativeOldPoint_fundamentalGroup_surjective G l x q
    exact hZero q₀
  let : Subsingleton (FundamentalGroup (NativeFilledPoint G l) o) :=
    ⟨fun a b => (hBase a).trans (hBase b).symm⟩
  apply (simply_connected_iff_unique_homotopic _).mpr
  refine ⟨⟨o⟩, fun a b => ?_⟩
  let p := Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath a b)
  let : Subsingleton (FundamentalGroup (NativeFilledPoint G l) a) :=
    (FundamentalGroup.fundamentalGroupMulEquivOfPath
      (PathConnectedSpace.somePath a o)).toEquiv.subsingleton
  refine ⟨⟨⟨p⟩, fun q => ?_⟩⟩
  have hq : q.trans p.symm = (1 : FundamentalGroup (NativeFilledPoint G l) a) :=
    @Subsingleton.elim (FundamentalGroup (NativeFilledPoint G l) a) inferInstance _ _
  calc
    q = (q.trans p.symm).trans p := by
      simp only [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
        Path.Homotopic.Quotient.trans_refl]
    _ = p := by
      rw [hq]
      exact Path.Homotopic.Quotient.refl_trans _

end Native

end WP.V5.Local.ConformalWitness.CuspDiskFamily
