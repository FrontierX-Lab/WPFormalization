import Papers.WP.Proof.Geometry.CyclicActionProper

noncomputable section
open scoped UpperHalfPlane MatrixGroups ENNReal
open Set Metric MeasureTheory
namespace WP.Geometry.HyperbolicModel.Axial.CyclicCoordinates
open Classification
variable (A:SL(2,ℝ)) (hA : 2 < |Matrix.trace A.val|)

section WithInstances
variable [DiscreteTopology (Subgroup.zpowers A)] [IsCancelSMul (Subgroup.zpowers A) ℍ]

/-- The actual metric tube around the projected actual axis in the actual
cyclic orbit surface. -/
def cyclicTube (w:ℝ) : Set (OrbitSurface (Subgroup.zpowers A)) :=
  {p | Metric.infDist p (OrbitSurface.projection (Subgroup.zpowers A) ''
    range (hyperbolicAxis A hA))<w}

omit [DiscreteTopology (Subgroup.zpowers A)] [IsCancelSMul (Subgroup.zpowers A) ℍ] in
theorem projection_injOn_tubePeriodStrip (w:ℝ) :
    Set.InjOn (OrbitSurface.projection (Subgroup.zpowers A)) (tubePeriodStrip A hA w) := by
  intro x hx y hy hxy
  obtain ⟨γ,hγ⟩ := (OrbitSurface.projection_eq_iff (Subgroup.zpowers A) x y).mp hxy
  obtain ⟨n,hn⟩ := Subgroup.mem_zpowers_iff.mp γ.property
  have hcoord := congrArg (fun z:ℍ => (coordinates A hA z).2) hγ
  change (coordinates A hA ((γ:SL(2,ℝ)) • x)).2=(coordinates A hA y).2 at hcoord
  rw [←hn,coordinates_zpow] at hcoord
  have hxi := ((mem_tubePeriodStrip A hA x w).mp hx).2
  have hyi := ((mem_tubePeriodStrip A hA y w).mp hy).2
  have hL := translationLength_pos A hA
  have hlo : (-1:ℝ)<n := (mul_lt_mul_iff_right₀ hL).mp (by
    dsimp at hcoord
    linarith [hxi.2,hyi.1])
  have hhi : (n:ℝ)<1 := (mul_lt_mul_iff_right₀ hL).mp (by
    dsimp at hcoord
    linarith [hyi.2,hxi.1])
  have hlo' : (-1:ℤ)<n := by exact_mod_cast hlo
  have hhi' : n<(1:ℤ) := by exact_mod_cast hhi
  have hn0 : n=0 := by omega
  change (γ:SL(2,ℝ)) • x=y at hγ
  rw [←hn,hn0,zpow_zero,one_smul] at hγ
  exact hγ

omit [IsCancelSMul (Subgroup.zpowers A) ℍ] in
theorem projection_image_tubePeriodStrip (w:ℝ) :
    OrbitSurface.projection (Subgroup.zpowers A) '' tubePeriodStrip A hA w=cyclicTube A hA w := by
  ext p
  constructor
  · rintro ⟨z,hz,rfl⟩
    change Metric.infDist _ _<w
    rw [infDist_cyclic_axis]
    have h := ((mem_tubePeriodStrip A hA z w).mp hz).1
    rwa [infDist_hyperbolicAxis] at h
  · intro hp
    obtain ⟨z,rfl⟩ := OrbitSurface.projection_surjective (Subgroup.zpowers A) p
    change Metric.infDist _ _<w at hp
    rw [infDist_cyclic_axis] at hp
    let n:ℤ := -toIcoDiv (translationLength_pos A hA) 0 (coordinates A hA z).2
    refine ⟨A^n • z,?_,?_⟩
    · rw [mem_tubePeriodStrip,infDist_hyperbolicAxis,coordinates_zpow]
      refine ⟨hp,?_⟩
      have hm := toIcoMod_mem_Ico (translationLength_pos A hA) 0 (coordinates A hA z).2
      simpa [n,toIcoMod,zsmul_eq_mul,sub_eq_add_neg] using hm
    · exact OrbitSurface.projection_smul (Subgroup.zpowers A)
        (⟨A^n,Subgroup.zpow_mem_zpowers A n⟩:Subgroup.zpowers A) z

/-- Area of the actual cyclic metric tube under its usual metric and area
instances. The public theorem below constructs these instances. -/
theorem area_cyclicTube_of_instances (w:ℝ) :
    OrbitSurface.area (Subgroup.zpowers A) (cyclicTube A hA w)=
      ENNReal.ofReal (2*translationLength A*Real.sinh w) := by
  rw [←projection_image_tubePeriodStrip,
    OrbitSurface.area_image (Subgroup.zpowers A) (measurableSet_tubePeriodStrip A hA w)
      (projection_injOn_tubePeriodStrip A hA w),volume_tubePeriodStrip]

/-- The exact original collar-area normalization, on the genuine cyclic
cover of any actual hyperbolic matrix, including negative trace. -/
theorem area_standard_cyclicTube_of_instances :
    OrbitSurface.area (Subgroup.zpowers A)
      (cyclicTube A hA (Real.arsinh (1/Real.sinh (translationLength A/2))))=
      ENNReal.ofReal (2*translationLength A/Real.sinh (translationLength A/2)) := by
  rw [area_cyclicTube_of_instances,Real.sinh_arsinh]
  congr 1
  ring

end WithInstances

/-- Unconditional actual cyclic tube area for any hyperbolic matrix. The
required inherited discrete topology and free action are supplied by proofs. -/
theorem area_cyclicTube (w:ℝ) :
    let := cyclic_discreteTopology A hA
    let := cyclic_isCancelSMul A hA
    OrbitSurface.area (Subgroup.zpowers A) (cyclicTube A hA w)=
      ENNReal.ofReal (2*translationLength A*Real.sinh w) := by
  let := cyclic_discreteTopology A hA
  let := cyclic_isCancelSMul A hA
  exact area_cyclicTube_of_instances A hA w

theorem area_standard_cyclicTube :
    let := cyclic_discreteTopology A hA
    let := cyclic_isCancelSMul A hA
    OrbitSurface.area (Subgroup.zpowers A)
      (cyclicTube A hA (Real.arsinh (1/Real.sinh (translationLength A/2))))=
      ENNReal.ofReal (2*translationLength A/Real.sinh (translationLength A/2)) := by
  let := cyclic_discreteTopology A hA
  let := cyclic_isCancelSMul A hA
  exact area_standard_cyclicTube_of_instances A hA

end WP.Geometry.HyperbolicModel.Axial.CyclicCoordinates
