import Papers.WP.Proof.Local.AnnularFibreBounds.RootWindows
import Papers.WP.Proof.Local.AnnularFibreBounds.Frames

noncomputable section
set_option autoImplicit false
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal
namespace WP.V5.Stage1.AnnularBound
open WP.V5.Local WP.V5.Local.Representation WP.V5.Stage1.CyclicModels
open WP.Geometry.HyperbolicModel.Axial WP.Geometry.HyperbolicModel.Axial.AxisClassification

/-- The exact root region in one genuine cusp period has the source's
2*sinh(R/2) bound, including closed displacement cutoff and R=0. -/
theorem parabolic_root_area (R : ℝ) (hR : 0≤R) :
    volume {z : ℍ | z.re∈Ico 0 1 ∧ dist z (projectSL (unipotent 1) • z)≤R}≤
      ENNReal.ofReal (2*Real.sinh (R/2)) := by
  by_cases he : R=0
  · subst R
    have he : {z : ℍ | z.re∈Ico 0 1 ∧ dist z (projectSL (unipotent 1) • z)≤0}=∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro z hz
      have hh:=parabolic_root_height 0 z hz.2
      norm_num at hh
    rw [he,measure_empty]
    exact zero_le
  · have hp : 0<R:=lt_of_le_of_ne hR (Ne.symm he)
    have hs : 0<Real.sinh (R/2):=Real.sinh_pos_iff.mpr (by linarith)
    have hy : 0<1/(2*Real.sinh (R/2)):=by positivity
    apply (measure_mono (μ:=volume) (show
      {z : ℍ | z.re∈Ico 0 1 ∧ dist z (projectSL (unipotent 1) • z)≤R}⊆
        closedCuspStrip 1 (1/(2*Real.sinh (R/2))) from
      fun z hz=>⟨hz.1,parabolic_root_height_pos R hp z hz.2⟩)).trans
    rw [volume_closedCuspStrip _ _ hy]
    apply le_of_eq
    congr 1
    field_simp

lemma parabolic_root_area_eq (R : ℝ) (hR : 0<R) :
    volume {z : ℍ | z.re∈Ico 0 1 ∧ dist z (projectSL (unipotent 1) • z)≤R}=
      ENNReal.ofReal (2*Real.sinh (R/2)) := by
  have he : {z : ℍ | z.re∈Ico 0 1 ∧ dist z (projectSL (unipotent 1) • z)≤R}=
      closedCuspStrip 1 (1/(2*Real.sinh (R/2))) := by
    ext z
    exact and_congr (Iff.rfl) (parabolic_root_height_iff R hR z)
  have hY : 0<1/(2*Real.sinh (R/2)):=by positivity
  rw [he,volume_closedCuspStrip _ _ hY]
  congr 1
  field_simp

lemma hyperbolic_root_area_prebound (L : ℝ) (hL : 0<L) (R : ℝ) (hR : 0≤R) :
    volume {z : ℍ | Real.log z.im∈Ico 0 L ∧ dist z (projectSL (diagonal L) • z)≤R}≤
      ENNReal.ofReal (2*L*Real.sinh (R/2)/Real.sinh (L/2)) := by
  let Q:=Real.sinh (R/2)/Real.sinh (L/2)
  have hQ : 0≤Q:=by dsimp [Q];positivity
  apply (measure_mono (μ:=volume) (show
    {z : ℍ | Real.log z.im∈Ico 0 L ∧ dist z (projectSL (diagonal L) • z)≤R}⊆
      {z : ℍ | |z.re/z.im|≤Q ∧ Real.log z.im∈Ico 0 L} from
    fun z hz=>⟨hyperbolic_root_slope L hL R hR z hz.2,hz.1⟩)).trans
  rw [volume_slope_strip Q L hQ]
  apply le_of_eq
  congr 1
  dsimp [Q]
  ring

/-- Actual standard-cylinder root area is bounded uniformly as L tends to0.
The exact coordinate Jacobian and physical length L give the cancellation. -/
theorem hyperbolic_root_area (L : ℝ) (hL : 0<L) (R : ℝ) (hR : 0≤R) :
    volume {z : ℍ | Real.log z.im∈Ico 0 L ∧ dist z (projectSL (diagonal L) • z)≤R}≤
      ENNReal.ofReal (4*Real.sinh (R/2)) := by
  let Q:=Real.sinh (R/2)/Real.sinh (L/2)
  have hQ : 0≤Q:=by dsimp [Q];positivity
  apply (measure_mono (μ:=volume) (show
    {z : ℍ | Real.log z.im∈Ico 0 L ∧ dist z (projectSL (diagonal L) • z)≤R}⊆
      {z : ℍ | |z.re/z.im|≤Q ∧ Real.log z.im∈Ico 0 L} from
    fun z hz=>⟨hyperbolic_root_slope L hL R hR z hz.2,hz.1⟩)).trans
  rw [volume_slope_strip Q L hQ]
  exact ENNReal.ofReal_le_ofReal (uniform_slope_strip_area_bound L hL R hR)

end WP.V5.Stage1.AnnularBound
