import Papers.WP.Proof.Geometry.HyperbolicPositiveLength
import Papers.WP.Proof.Geometry.ActualFilledNormal.ClassCuspUnitFrame
import Papers.WP.Proof.Spectral.Funnel.CuspClasses.PeripheralCuspClassEquivalence
import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.DeckParabolicCharacterization

/-! A nonaxial endpoint can be moved into every neighborhood of one of the
same original filled cusp centers. This handles the identity by period zero. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
open Set Metric _root_.Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Local.BorderedSource

open WP.External.ShortLoopStraighteningGeometry
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps
open WP.Geometry.HyperbolicMargulis
open WP.Geometry.HyperbolicModel.Axial.AxisClassification
open WP.Geometry.HyperbolicModel.Axial.ParabolicDeformation (horizontal)
open WP.Geometry.HyperbolicModel.FreeLoops
open WP.V5.Local.ConformalWitness.CuspDiskFamily WP.V5.Local.ConformalWitness.CuspPuncturedDisk
open WP.V5.Local.ConformalWitness.FilledComplex
open WP.V5.Spectral.ActualFilledNormal WP.V5.Spectral.UniformCusps
open WP.V5.Spectral.CuspEuclideanArea
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.BasedCarrier WP.V5.Local.FN
open WP.V5.Spectral.ActualCuspCountProof
open WP.V5.Local.ConformalWitness.ScreenedFiniteCap (parabolic_iff_not_axial_of_deck)

variable (Γ : Subgroup SL(2,ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
local notation "OldSL" => WP.Geometry.HyperbolicModel.OrbitSurface Γ
local notation "proj" => WP.Geometry.HyperbolicModel.OrbitSurface.projection Γ

/-- A conjugate power of a primitive cusp word admits free representatives
in every prescribed neighborhood of the actual added point. -/
theorem freelyHomotopic_in_original_cusp_neighborhood
    (f : ClosedLoop OldSL) (F : C(unitInterval,ℍ)) (hF : proj ∘ F = f.map)
    (γ : Γ) (hEnd : F 1 = (γ : SL(2,ℝ)) • F 0)
    (a : primitiveParabolics Γ) (d : Γ) (n : ℤ) (hγ : γ = d * a.val^n * d⁻¹)
    (U : Set (FilledPoint Γ)) (hU : IsOpen U)
    (hc : newPoint Γ (Quotient.mk (parabolicCuspSetoid Γ) a) ∈ U) :
    ∃ g : ClosedLoop OldSL, f.FreelyHomotopic g ∧ ∀ t, oldPoint Γ (g.map t) ∈ U := by
  let c : ParabolicCuspClass Γ := Quotient.mk (parabolicCuspSetoid Γ) a
  let F' : C(unitInterval,ℍ) :=
    ⟨fun t => ((d : SL(2,ℝ))⁻¹) • F t, ((isometry_smul ℍ ((d : SL(2,ℝ))⁻¹)).continuous).comp F.continuous⟩
  have hF' : proj ∘ F' = f.map := by
    funext t
    exact (WP.Geometry.HyperbolicModel.OrbitSurface.projection_smul Γ d⁻¹ (F t)).trans (congrFun hF t)
  have hEnd' : F' 1 = ((a.val^n : Γ) : SL(2,ℝ)) • F' 0 := by
    change (d : SL(2,ℝ))⁻¹ • F 1 = _
    rw [hEnd,hγ]
    simp only [Subgroup.coe_mul,Subgroup.coe_inv,mul_smul,inv_smul_smul,F',ContinuousMap.coe_mk]
  obtain ⟨g,σ,_,hσ⟩ := group_parabolic_unit_frame Γ c a rfl
  let P : SL(2,ℝ) := (g : SL(2,ℝ)) * classUnitFrame Γ c
  have hFrame (z : ℍ) : inFrame P (a.val : SL(2,ℝ)) • z = σ +ᵥ z := by
    change (P⁻¹ * (a.val : SL(2,ℝ)) * P) • z = _
    rw [mul_smul,mul_smul]
    change P⁻¹ • ((a.val : SL(2,ℝ)) • (P • z)) = _
    rw [show (a.val : SL(2,ℝ)) • (P • z) = P • (σ +ᵥ z) from hσ z,inv_smul_smul]
  have hAct (z : ℍ) : ((a.val^n : Γ) : SL(2,ℝ)) • (P • z) =
      P • (unipotent ((n : ℝ)*σ) • z) := by
    have hPow : inFrame P ((a.val^n : Γ) : SL(2,ℝ)) = (inFrame P (a.val : SL(2,ℝ)))^n := by
      rw [Subgroup.coe_zpow]
      simpa only [MulAut.conj_apply,inv_inv,inFrame] using map_zpow (MulAut.conj P⁻¹) (a.val : SL(2,ℝ)) n
    have h := zpow_horizontal_action (inFrame P (a.val : SL(2,ℝ))) σ hFrame n z
    rw [←hPow] at h
    unfold inFrame at h
    simp only [mul_smul] at h
    apply (isometry_smul ℍ P⁻¹).injective
    change P⁻¹ • (((a.val^n : Γ) : SL(2,ℝ)) • (P • z)) =
      P⁻¹ • (P • (unipotent ((n:ℝ)*σ) • z))
    rw [h,inv_smul_smul,unipotent_smul]
  let zeroDisk : FillDisk := ⟨0,by simpa only [norm_zero] using cuspDiskRadius_pos fillCut⟩
  have hCenter : centerChart Γ c zeroDisk ∈ U := by
    simpa [centerChart,zeroDisk,c] using hc
  have hOpen : IsOpen (centerChart Γ c ⁻¹' U) := (continuous_centerChart Γ c).isOpen_preimage _ hU
  obtain ⟨ε,hε,hBall⟩ := Metric.mem_nhds_iff.mp (hOpen.mem_nhds hCenter)
  let y := max (uniformHeight fillCut) (max 0 (-Real.log ε / (2*Real.pi))) + 1
  have hHeight : uniformHeight fillCut < y := by
    dsimp only [y]
    linarith only [show uniformHeight fillCut ≤ max (uniformHeight fillCut) (max 0 (-Real.log ε / (2*Real.pi))) from le_max_left _ _]
  have hy : 0 < y := by
    dsimp only [y]
    have hh := (le_max_left (0:ℝ) (-Real.log ε / (2*Real.pi))).trans
      (le_max_right (uniformHeight fillCut) (max 0 (-Real.log ε / (2*Real.pi))))
    linarith only [hh]
  have hLog : -Real.log ε / (2*Real.pi) < y := by
    dsimp only [y]
    linarith only [le_max_right (0:ℝ) (-Real.log ε / (2*Real.pi)),
      le_max_right (uniformHeight fillCut) (max 0 (-Real.log ε / (2*Real.pi)))]
  have hEps : Real.exp (-2*Real.pi*y) < ε := by
    rw [←Real.exp_log hε]
    apply Real.exp_lt_exp.mpr
    have h := (div_lt_iff₀ (show 0 < 2*Real.pi by positivity)).mp hLog
    nlinarith only [h]
  refine ⟨parabolicLoop Γ (a.val^n) P ((n:ℝ)*σ) hAct y hy,
    freelyHomotopic_parabolicLoop Γ f F' hF' (a.val^n) hEnd' P ((n:ℝ)*σ) hAct y hy,?_⟩
  intro t
  let w := horizontal ((n:ℝ)*σ) y hy t.val
  let z := P • w
  have hz : (P⁻¹ • z).im = y := by
    rw [show P⁻¹ • z = w from inv_smul_smul P w]
    simp [w,horizontal]
  have hStock := oldPoint_mem_center_source_of_unit_height Γ c g z (by rwa [hz])
  let v : FillDisk := ⟨centerFilledChart Γ c (oldPoint Γ (proj z)),by
    have he := (centerFilledChart Γ c).map_source hStock
    rwa [centerFilledChart_target] at he⟩
  have hRead : centerChart Γ c v = oldPoint Γ (proj z) := by
    have h := (centerFilledChart Γ c).left_inv hStock
    rw [centerFilledChart_symm_apply Γ c _ v.property] at h
    exact h
  have hv : dist v zeroDisk < ε := by
    change dist v.val (0:ℂ) < ε
    rw [dist_zero_right]
    change ‖centerFilledChart Γ c (oldPoint Γ (proj z))‖ < ε
    rw [class_center_coordinate_all_decks Γ c g z (by rwa [hz]),expDisk_norm,UpperHalfPlane.coe_im,hz]
    exact hEps
  exact hRead ▸ hBall hv

/-- For the original complete labelled reference any nonaxial endpoint
is trapped, up to free homotopy, in one actual filled cusp chart. -/
theorem reference_nonaxial_loop_homotopic_near_one_cusp
    {R : CofiniteSurfaceGroup} {k : ℕ} (P : PeripheralSystem R.val (k+1))
    (l : SL2Lift (Deck R.val)) [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
    (f : ClosedLoop (WP.Geometry.HyperbolicModel.OrbitSurface l.group))
    (F : C(unitInterval,ℍ)) (hF : WP.Geometry.HyperbolicModel.OrbitSurface.projection l.group ∘ F = f.map)
    (γ : l.group) (hEnd : F 1 = (γ : SL(2,ℝ)) • F 0)
    (hNon : ¬ IsAxial (l.equivalence γ : PSL2)) :
    ∃ j : Fin (k+1), ∀ U : Set (FilledPoint l.group), IsOpen U →
      newPoint l.group (peripheralCuspClass R.val l P j) ∈ U →
        ∃ g : ClosedLoop (WP.Geometry.HyperbolicModel.OrbitSurface l.group),
          f.FreelyHomotopic g ∧ ∀ t, oldPoint l.group (g.map t) ∈ U := by
  by_cases hOne : γ = 1
  · refine ⟨0,fun U hU hc => ?_⟩
    exact freelyHomotopic_in_original_cusp_neighborhood l.group f F hF γ hEnd
      (peripheralPrimitive R.val l P 0) 1 0 (by simp [hOne]) U hU hc
  have hne : (l.equivalence γ : PSL2) ≠ 1 := by
    intro h
    apply hOne
    exact l.equivalence.injective ((Subtype.ext h).trans l.equivalence.map_one.symm)
  have hPar := (parabolic_iff_not_axial_of_deck R.val _ (l.equivalence γ).property hne).mpr hNon
  obtain ⟨j,d,n,_,hγ⟩ := (P.complete (l.equivalence γ)).mp hPar
  let a := peripheralPrimitive R.val l P j
  let d' := l.equivalence.symm d
  have hWord : γ = d' * a.val^n * d'⁻¹ := by
    apply l.equivalence.injective
    simpa only [a,d',peripheralPrimitive,map_mul,map_zpow,map_inv,peripheralLift_project,
      MulEquiv.apply_symm_apply] using hγ
  exact ⟨j,fun U hU hc => freelyHomotopic_in_original_cusp_neighborhood l.group f F hF γ hEnd a d' n hWord U hU hc⟩

end WP.V5.Local.BorderedSource
