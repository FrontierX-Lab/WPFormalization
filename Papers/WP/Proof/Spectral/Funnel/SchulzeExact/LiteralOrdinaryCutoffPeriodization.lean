import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.PhysicalEndPartitionCutoff
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.ActualGreenEndCutoffLift
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.LiteralEndCutoffPeriodization
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.ActualOrdinaryCuspProfileTransport
import Papers.WP.Proof.Geometry.ActualCuspRelativeFactor.ClassHeight

/-! The actual moving ordinary cusp cutoffs are continuous finite
periodizations of the physical primitive displacement. -/

noncomputable section
set_option autoImplicit false

open Set
open scoped NNReal MatrixGroups UpperHalfPlane

namespace WP.V5.Spectral.SchulzeExact

open WP.Geometry.HyperbolicModel Axial AxisClassification WP.Geometry.HyperbolicMargulis
open WP.Geometry.HyperbolicCusps WP.V5.Spectral.CuspRelative WP.V5.Spectral.UniformCusps
open WP.V5.Spectral.FunnelWaistBorel WP.V5.Task2.CriticalMoving
open WP.Geometry.HyperbolicDirichlet WP.V5.Spectral.ActualFilledNormal

local instance (s : ℝ≥0) : DiscreteTopology (sourceGroup s) :=
  literalNormalSourceFamily.discrete s

local instance (s : ℝ≥0) : IsCancelSMul (sourceGroup s) ℍ :=
  literalNormalSourceFamily.free s

/-- The actual squared cusp cutoff, saturated at the already constant
physical plateau when the primitive displacement becomes arbitrarily small. -/
def literalOrdinaryCuspSquaredProfile (e m d : ℝ) : ℝ≥0 :=
  Real.toNNReal ((physicalEndExteriorCutoff (uniformHeight m) (uniformHeight e)
    (uniformHeight (max e (d/2))))^2)

private theorem uniformHeight_strictAnti_pos {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    uniformHeight b < uniformHeight a := by
  unfold uniformHeight
  apply one_div_lt_one_div_of_lt (mul_pos (by norm_num) (Real.sinh_pos_iff.mpr ha))
  exact mul_lt_mul_of_pos_left (Real.sinh_lt_sinh.mpr hab) (by norm_num)

/-- The stationary normalized cusp profile is continuous as a function
of the marked original primitive displacement. -/
theorem continuous_literalOrdinaryCuspSquaredProfile (e m : ℝ) (he : 0 < e) :
    Continuous (literalOrdinaryCuspSquaredProfile e m) := by
  have hM : Continuous (fun d : ℝ => max e (d/2)) := continuous_const.max (continuous_id.div_const 2)
  have hD : Continuous (fun d : ℝ => uniformHeight (max e (d/2))) := by
    unfold uniformHeight
    apply continuous_const.div ((Real.continuous_sinh.comp hM).const_mul 2)
    intro d
    exact (mul_pos (by norm_num) (Real.sinh_pos_iff.mpr (he.trans_le (le_max_left _ _)))).ne'
  exact continuous_real_toNNReal.comp
    (((physical_end_cutoffs_contDiff (uniformHeight m) (uniformHeight e)).1.continuous.comp hD).pow 2)

private theorem literal_ordinary_profile_zero (e m d : ℝ) (he : 0 < e) (hem : e < m)
    (hd : 2*m ≤ d) : literalOrdinaryCuspSquaredProfile e m d = 0 := by
  have hM : m ≤ max e (d/2) := le_trans (by linarith only [hd]) (le_max_right _ _)
  have hH : uniformHeight (max e (d/2)) ≤ uniformHeight m := by
    rcases hM.eq_or_lt with h | h
    · rw [← h]
    · exact (uniformHeight_strictAnti_pos (he.trans hem) h).le
  have h := (physical_end_cutoffs_left (uniformHeight_strictAnti_pos he hem) hH).1
  simp only [literalOrdinaryCuspSquaredProfile,h,zero_pow (by decide : (2:ℕ) ≠ 0),Real.toNNReal_zero]

private theorem literal_ordinary_profile_original_height (A P : SL(2,ℝ))
    (hForm : inFrame P A = unipotent 1 ∨ inFrame P A = -unipotent 1)
    (x : ℍ) (hMove : A • x ≠ x) (e m : ℝ) (he : 0 < e) (hem : e < m) :
    literalOrdinaryCuspSquaredProfile e m (dist x (A • x)) =
      Real.toNNReal ((physicalEndExteriorCutoff (uniformHeight m) (uniformHeight e)
        (P⁻¹ • x).im)^2) := by
  let d := dist x (A • x)
  have hd : 0 < d := dist_pos.mpr hMove.symm
  have hHeight := normalized_height_of_parabolic_displacement P A 1 one_ne_zero hForm x
  rw [abs_one,div_one] at hHeight
  change uniformHeight (d/2) = (P⁻¹ • x).im at hHeight
  rcases le_or_gt e (d/2) with h | h
  · change Real.toNNReal ((physicalEndExteriorCutoff (uniformHeight m) (uniformHeight e)
      (uniformHeight (max e (d/2))))^2) = _
    rw [max_eq_right h,hHeight]
  · have hs : uniformHeight e ≤ (P⁻¹ • x).im := by
      rw [← hHeight]
      exact (uniformHeight_strictAnti_pos (half_pos hd) h).le
    change Real.toNNReal ((physicalEndExteriorCutoff (uniformHeight m) (uniformHeight e)
      (uniformHeight (max e (d/2))))^2) = _
    rw [max_eq_left h.le,
      (physical_end_cutoffs_right (uniformHeight_strictAnti_pos he hem) le_rfl).1,
      (physical_end_cutoffs_right (uniformHeight_strictAnti_pos he hem) hs).1]

/-- Any original ordinary cusp whose descended cutoff uses the actual
unit-width radial formula has joint squared continuity on compact lifts. -/
theorem continuousOn_actual_ordinary_squared_cutoff
    (S : Set ℝ≥0) (K : Set ℍ) (hK : IsCompact K) (g : FreeGroup Bool)
    (P : ℝ≥0 → SL(2,ℝ)) (χ : (s : ℝ≥0) → OrbitSurface (sourceGroup s) → ℝ)
    (d e m : ℝ) (he : 0 < e) (hem : e < m) (hmQ : m < d)
    (hForm : ∀ s ∈ S, inFrame (P s) (wordMatrix (s : ℝ) g) = unipotent 1 ∨
      inFrame (P s) (wordMatrix (s : ℝ) g) = -unipotent 1)
    (hMove : ∀ s ∈ S, ∀ x : ℍ, wordMatrix (s : ℝ) g • x ≠ x)
    (hOn : ∀ s ∈ S, ∀ x ∈ displacementRegion (wordMatrix (s : ℝ) g) d,
      χ s (OrbitSurface.projection (sourceGroup s) x) =
        physicalEndExteriorCutoff (uniformHeight m) (uniformHeight e) ((P s)⁻¹ • x).im)
    (hOff : ∀ s ∈ S, ∀ q ∉ OrbitSurface.projection (sourceGroup s) ''
      displacementRegion (wordMatrix (s : ℝ) g) d, χ s q = 0) :
    ContinuousOn (fun p : ℝ≥0 × ℍ => (χ p.1 (OrbitSurface.projection (sourceGroup p.1) p.2))^2)
      (S ×ˢ K) := by
  let f (p : (ℝ≥0 × ℍ) × ℝ) := literalOrdinaryCuspSquaredProfile e m p.2
  have hF : Continuous f := (continuous_literalOrdinaryCuspSquaredProfile e m he).comp continuous_snd
  have hc := continuousOn_literal_displacement_cutoff g f hF (2*m) (by linarith) (fun p d hd =>
    literal_ordinary_profile_zero e m d he hem hd.le) K hK
  apply (NNReal.continuous_coe.comp_continuousOn (hc.mono (Set.prod_mono (subset_univ S) Subset.rfl))).congr
  intro p hp
  let A := wordMatrix (p.1 : ℝ) g
  let V := displacementRegion A d
  let P' (x : ℝ≥0 × ℝ) := literalOrdinaryCuspSquaredProfile e m x.2
  let χ₂ (q : OrbitSurface (sourceGroup p.1)) := Real.toNNReal ((χ p.1 q)^2)
  have h := literal_end_cutoff_projection_periodization p.1 g univ V P' χ₂
    (fun _ _ _ => mem_univ _) (by
    intro x _ hx
    dsimp only [χ₂,P']
    rw [hOn p.1 hp.1 x hx]
    exact (literal_ordinary_profile_original_height A (P p.1) (hForm p.1 hp.1) x
      (hMove p.1 hp.1 x) e m he hem).symm) (by
    intro x _ hx
    have hd : 2 * d ≤ dist x (A • x) := le_of_not_gt hx
    exact literal_ordinary_profile_zero e m _ he hem (by linarith only [hd,hmQ])) (by
    intro q hq
    simp only [χ₂,hOff p.1 hp.1 q hq,zero_pow (by decide : (2 : ℕ) ≠ 0),Real.toNNReal_zero]) p.2 (mem_univ _)
  change _ = ((literalDisplacementCutoff g f p : ℝ≥0) : ℝ)
  rw [show literalDisplacementCutoff g f p = χ₂ (OrbitSurface.projection (sourceGroup p.1) p.2) from h]
  exact (Real.coe_toNNReal _ (sq_nonneg _)).symm


/-- The complete physical cutoff in each original ordinary frame
continues jointly in the parameter by the same marked displacement. -/
theorem continuousOn_literal_ordinary_squared_cutoff
    (S : Set ℝ≥0) (K : Set ℍ) (hK : IsCompact K) (i : Fin 2)
    (χ : (s : ℝ≥0) → OrbitSurface (sourceGroup s) → ℝ)
    (d e m : ℝ) (he : 0 < e) (hem : e < m) (hmd : m < d)
    (hOn : ∀ s ∈ S, ∀ y : ℍ,
      actualGreenEndCutoffLift (displacementRegion (originalOrdinaryCuspPrimitive s i).val d)
        (χ s) (originalOrdinaryCuspFrame s i • y) =
          physicalEndExteriorCutoff (uniformHeight m) (uniformHeight e) y.im)
    (hOff : ∀ s ∈ S, ∀ q ∉ OrbitSurface.projection (sourceGroup s) ''
      displacementRegion (originalOrdinaryCuspPrimitive s i).val d, χ s q = 0) :
    ContinuousOn (fun p : ℝ≥0 × ℍ => (χ p.1 (OrbitSurface.projection (sourceGroup p.1) p.2))^2)
      (S ×ˢ K) := by
  let g : FreeGroup Bool := ![FreeGroup.of true,FreeGroup.of false] i
  have hg (s : ℝ≥0) :
      (originalOrdinaryCuspPrimitive s i).val.val = wordMatrix (s : ℝ) g := by
    fin_cases i <;> rfl
  apply continuousOn_actual_ordinary_squared_cutoff S K hK g
    (fun s => originalOrdinaryCuspFrame s i) χ d e m he hem hmd
  · intro s hs
    exact Or.inl ((hg s) ▸ original_ordinary_cusp_frame_period_one s i)
  · intro s hs x h
    have h' : (originalOrdinaryCuspPrimitive s i).val • x = x := by
      change (originalOrdinaryCuspPrimitive s i).val.val • x = x
      rwa [hg]
    exact (originalOrdinaryCuspPrimitive s i).property.1 (IsCancelSMul.eq_one_of_smul h')
  · intro s hs x hx
    let a := originalOrdinaryCuspPrimitive s i
    let P := originalOrdinaryCuspFrame s i
    let y := P⁻¹ • x
    have hx' : x ∈ displacementRegion a.val d := by
      change x ∈ displacementRegion (a.val : SL(2, ℝ)) d
      rwa [hg]
    have h := hOn s hs y
    rw [show P • y = x from smul_inv_smul P x,actualGreenEndCutoffLift,indicator_of_mem hx'] at h
    exact h
  · intro s hs q hq
    apply hOff s hs q
    simpa only [show ((originalOrdinaryCuspPrimitive s i).val : SL(2, ℝ))
      = wordMatrix (s : ℝ) g from hg s] using hq

end WP.V5.Spectral.SchulzeExact
