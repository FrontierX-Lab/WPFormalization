import Papers.WP.Proof.Geometry.DeterminantGeometry
import Papers.WP.Proof.Geometry.ComplexConeArguments
import Papers.WP.Proof.Geometry.ProperConeAngleIntervals
import Papers.WP.Proof.Geometry.PositiveConeAngles
import Mathlib.Analysis.SpecialFunctions.Complex.CircleMap
import Mathlib.Logic.Equiv.Fin.Rotate

/-! Two adjacent planar rails meet exactly at their common sector seam.
An oriented gap smaller than one turn chooses its actual angular midpoint,
so each half-corner has an invertible linear map and meets the other one
only along the common radial coordinate. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set

namespace WP.V5.Stage1.GeodesicNeighborhood

open WP.Geometry.EuclideanConvexFan WP.Geometry.CircularSectors

private theorem cross_add_first (a b c : ℂ) : cross (a + b) c = cross a c + cross b c := by
  rw [cross_swap (a + b) c, cross_add_right, cross_swap c a, cross_swap c b]
  ring

/-- The exact linear cone coordinates give a global homeomorphism whenever
the two actual edge directions are linearly independent. -/
def cornerLinearHomeomorph (u v : ℂ) (h : cross u v ≠ 0) : (ℝ × ℝ) ≃ₜ ℂ where
  toFun p := p.1 • u + p.2 • v
  invFun z := (cross z v / cross u v, cross u z / cross u v)
  left_inv := by
    intro p
    apply Prod.ext
    · change cross (p.1 • u + p.2 • v) v / cross u v = p.1
      simp only [cross_add_first, cross_smul_left, cross_self, mul_zero, add_zero]
      exact mul_div_cancel_right₀ p.1 h
    · change cross u (p.1 • u + p.2 • v) / cross u v = p.2
      simp only [cross_add_right, cross_smul_right, cross_self, mul_zero, zero_add]
      exact mul_div_cancel_right₀ p.2 h
  right_inv z := (WP.Geometry.HyperbolicGaussBonnet.cross_positive_cone_identity u z v h).symm
  continuous_toFun := (continuous_fst.smul continuous_const).add
    (continuous_snd.smul continuous_const)
  continuous_invFun := by
    have h₁ : Continuous (fun z => cross z v) := by unfold cross; fun_prop
    have h₂ : Continuous (cross u) := (crossCLM u).continuous.congr fun z => crossCLM_apply u z
    exact (h₁.div_const _).prodMk (h₂.div_const _)

@[simp] theorem cornerLinearHomeomorph_apply (u v : ℂ) (h : cross u v ≠ 0) (s t : ℝ) :
    cornerLinearHomeomorph u v h (s, t) = s • u + t • v := rfl

/-- With the literal vertex as origin, the nonnegative product maps onto
exactly the closed actual half-corner cone. -/
theorem cornerLinearHomeomorph_image_nonnegative (u v : ℂ) (h : cross u v ≠ 0) :
    cornerLinearHomeomorph u v h '' (Ici 0 ×ˢ Ici 0) = positiveCone u v := by
  ext z
  constructor
  · rintro ⟨⟨s, t⟩, ⟨hs, ht⟩, rfl⟩
    exact ⟨s, t, hs, ht, rfl⟩
  · rintro ⟨s, t, hs, ht, rfl⟩
    exact ⟨(s, t), ⟨hs, ht⟩, rfl⟩

private theorem cross_exp_i (a b : ℝ) :
    cross (Complex.exp (a * Complex.I)) (Complex.exp (b * Complex.I)) = Real.sin (b-a) := by
  rw [Complex.exp_ofReal_mul_I, Complex.exp_ofReal_mul_I]
  simp only [cross, Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero,
    zero_add, add_zero, Real.sin_sub]
  ring

/-- Each true counterclockwise gap with different rays splits at its own
angular midpoint into two pointed planar cones. -/
theorem oriented_corner_midpoint {a b : ℝ} (h₁ : a < b) (h₂ : b < a + 2 * Real.pi) :
    let u := Complex.exp (a * Complex.I)
    let θ : ℝ := (a+b)/2
    let v := Complex.exp ((θ : ℂ) * Complex.I)
    let w := Complex.exp (b * Complex.I)
    0 < cross u v ∧ 0 < cross v w := by
  dsimp only
  rw [cross_exp_i, cross_exp_i]
  exact ⟨Real.sin_pos_of_pos_of_lt_pi (by linarith only [h₁]) (by linarith only [h₂]),
    Real.sin_pos_of_pos_of_lt_pi (by linarith only [h₁]) (by linarith only [h₂])⟩

/-- The two closed half-corners coincide precisely along the common radial
seam, with the physical collar parameter uniquely preserved there. -/
theorem adjacent_corner_fibres {u v w : ℂ} (hu : 0 < cross u v) (hw : 0 < cross v w)
    {s t r q : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    (he : s • u + r • v = t • w + q • v) : s = 0 ∧ t = 0 ∧ r = q := by
  have hx : s * cross u v = -(t * cross v w) := by
    have h := congrArg (fun z : ℂ => cross z v) he
    simp only [cross_add_first, cross_smul_left, cross_self, mul_zero, add_zero] at h
    rw [cross_swap w v, mul_neg] at h
    exact h
  have hy₁ : 0 ≤ s * cross u v := mul_nonneg hs hu.le
  have hy₂ : 0 ≤ t * cross v w := mul_nonneg ht hw.le
  have hsz : s * cross u v = 0 := by linarith only [hx, hy₁, hy₂]
  have htz : t * cross v w = 0 := by linarith only [hx, hy₁, hy₂]
  have hs₀ := (mul_eq_zero.mp hsz).resolve_right hu.ne'
  have ht₀ := (mul_eq_zero.mp htz).resolve_right hw.ne'
  have hv : v ≠ 0 := fun h => hu.ne' (by rw [h, cross_zero_right])
  have hEq : r • v = q • v := by simpa only [hs₀, ht₀, zero_smul, zero_add] using he
  exact ⟨hs₀, ht₀, (smul_left_injective ℝ hv) hEq⟩

/-- The genuine unit direction of an unwrapped real angle. -/
def unitRay (t : ℝ) : ℂ := Complex.exp (t * Complex.I)

private theorem unitRay_div (s t : ℝ) : unitRay s / unitRay t = unitRay (s-t) := by
  rw [unitRay, unitRay, unitRay, ←Complex.exp_sub, Complex.ofReal_sub, sub_mul]

/-- The written unwrapped angular sector, including its original two radial
edges and the vertex. This model works across the principal argument cut. -/
def closedAngularSector (a b : ℝ) : Set ℂ :=
  {z | ∃ r : ℝ, 0 ≤ r ∧ ∃ θ ∈ Icc a b, z = r • unitRay θ}

/-- On a positively oriented gap under π, the explicit angular sector is
the exact image of the nonnegative real quadrant in the actual two rays. -/
theorem cone_eq_closedAngularSector {a b : ℝ} (h₁ : a < b) (h₂ : b < a + Real.pi) :
    positiveCone (unitRay a) (unitRay b) = closedAngularSector a b := by
  have hδ : 0 < b-a := sub_pos.mpr h₁
  have hδπ : b-a < Real.pi := by linarith only [h₂]
  have hA : unitRay a ≠ 0 := Complex.exp_ne_zero _
  have hArg (s : ℝ) (hs₀ : a ≤ s) (hs₁ : s ≤ b) :
      (unitRay s / unitRay a).arg = s-a := by
    rw [unitRay_div]
    exact WP.Geometry.ConeAnglePartitions.principal_arg_exp (s-a)
      ⟨by linarith only [hs₀, Real.pi_pos], (sub_le_sub_right hs₁ _).trans hδπ.le⟩
  have hRayIm (t : ℝ) : (unitRay t).im = Real.sin t := by
    change (Complex.exp ((t : ℂ) * Complex.I)).im = _
    rw [Complex.exp_ofReal_mul_I]
    simp [Complex.sin_ofReal_re]
  have hIm : 0 < (unitRay b / unitRay a).im := by
    rw [unitRay_div, hRayIm]
    exact Real.sin_pos_of_pos_of_lt_pi hδ hδπ
  ext z
  rcases eq_or_ne z 0 with rfl | hz
  · exact ⟨fun _ => ⟨0, le_rfl, a, ⟨le_rfl, h₁.le⟩, by simp⟩,
      fun _ => ⟨0, 0, le_rfl, le_rfl, by simp⟩⟩
  · rw [←mem_properCircularSector_iff_positiveCone _ _ _ hA hz hIm]
    constructor
    · intro h
      have hh : 0 ≤ (z / unitRay a).arg ∧ (z / unitRay a).arg ≤ b-a := by
        simpa only [properCircularSector, mem_ofPred_eq, hArg b h₁.le le_rfl] using h
      let θ := a + (z / unitRay a).arg
      refine ⟨‖z / unitRay a‖, norm_nonneg _, θ, ⟨by dsimp [θ]; linarith only [hh.1],
        by dsimp [θ]; linarith only [hh.2]⟩, ?_⟩
      have hR : unitRay θ = unitRay a * unitRay (z / unitRay a).arg := by
        rw [unitRay, unitRay, unitRay, ←Complex.exp_add]
        congr 1
        change ((↑(a + (z / unitRay a).arg) : ℂ) * Complex.I) = _
        rw [Complex.ofReal_add, add_mul]
        rfl
      have hc := Complex.norm_mul_exp_arg_mul_I (z / unitRay a)
      rw [hR, Complex.real_smul, ←mul_assoc, mul_comm (↑‖z / unitRay a‖ : ℂ) (unitRay a), mul_assoc]
      rw [show (↑‖z / unitRay a‖ : ℂ) * unitRay (z / unitRay a).arg = z / unitRay a from hc]
      exact (mul_div_cancel₀ z hA).symm
    · rintro ⟨r, hr, θ, hθ, he⟩
      have hrpos : 0 < r := hr.lt_of_ne fun hrz => hz (he.trans (by rw [←hrz, zero_smul]))
      change 0 ≤ (z / unitRay a).arg ∧ (z / unitRay a).arg ≤ (unitRay b / unitRay a).arg
      rw [he, Complex.real_smul, mul_div_assoc, Complex.arg_real_mul _ hrpos,
        hArg θ hθ.1 hθ.2, hArg b h₁.le le_rfl]
      exact ⟨sub_nonneg.mpr hθ.1, sub_le_sub_right hθ.2 _⟩

/-- The two half-corners at the actual midpoint cover the entire oriented
sector, including the case where that sector is wider than a half-turn. -/
theorem midpoint_cones_cover_sector {a b : ℝ} (h₁ : a < b) (h₂ : b < a + 2 * Real.pi) :
    positiveCone (unitRay a) (unitRay ((a+b)/2)) ∪
      positiveCone (unitRay ((a+b)/2)) (unitRay b) = closedAngularSector a b := by
  rw [cone_eq_closedAngularSector (by linarith only [h₁]) (by linarith only [h₂]),
    cone_eq_closedAngularSector (by linarith only [h₁]) (by linarith only [h₂])]
  ext z
  constructor
  · rintro (⟨r, hr, θ, hθ, he⟩ | ⟨r, hr, θ, hθ, he⟩)
    · exact ⟨r, hr, θ, ⟨hθ.1, hθ.2.trans (by linarith only [h₁])⟩, he⟩
    · exact ⟨r, hr, θ, ⟨(show a ≤ (a+b)/2 by linarith only [h₁]).trans hθ.1, hθ.2⟩, he⟩
  · rintro ⟨r, hr, θ, hθ, he⟩
    rcases le_total θ ((a+b)/2) with h | h
    · exact Or.inl ⟨r, hr, θ, ⟨hθ.1, h⟩, he⟩
    · exact Or.inr ⟨r, hr, θ, ⟨h, hθ.2⟩, he⟩

/-- Unwrap the next angle in the finite ordered vertex cycle. The last
sector ends at the first physical ray plus one full turn. -/
def cyclicSectorEnd {n : ℕ} (angle : Fin n → ℝ) (i : Fin n) : ℝ :=
  if h : i.val + 1 < n then angle ⟨i.val + 1, h⟩ else angle ⟨0, i.pos⟩ + 2 * Real.pi

private theorem exists_cyclic_angle_interval {n : ℕ} (hn : 0 < n) (angle : Fin n → ℝ)
    (hOrd : StrictMono angle) (θ : ℝ)
    (hθ : θ ∈ Icc (angle ⟨0, hn⟩) (angle ⟨0, hn⟩ + 2 * Real.pi)) :
    ∃ i : Fin n, θ ∈ Icc (angle i) (cyclicSectorEnd angle i) := by
  classical
  let S := Finset.univ.filter fun i : Fin n => angle i ≤ θ
  have hS : S.Nonempty := ⟨⟨0, hn⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hθ.1⟩⟩
  let i := S.max' hS
  have hm : i ∈ S := Finset.max'_mem S hS
  refine ⟨i, (Finset.mem_filter.mp hm).2, ?_⟩
  unfold cyclicSectorEnd
  split_ifs with h
  · by_contra! hb
    let j : Fin n := ⟨i.val+1, h⟩
    have hj : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb.le⟩
    have hjle : j ≤ i := Finset.le_max' S j hj
    exact (not_lt_of_ge hjle) (show i.val < j.val from Nat.lt_succ_self _)
  · exact hθ.2

private theorem unitRay_periodic : Function.Periodic unitRay (2 * Real.pi) := by
  have hMap : circleMap 0 1 = unitRay := by
    funext t
    simp [circleMap, unitRay]
  exact hMap ▸ periodic_circleMap 0 1

private theorem full_angular_sector (a : ℝ) : closedAngularSector a (a + 2 * Real.pi) = univ := by
  ext z
  refine ⟨fun _ => mem_univ _, fun _ => ?_⟩
  let θ := toIocMod Real.two_pi_pos a z.arg
  let k := toIocDiv Real.two_pi_pos a z.arg
  have hθ : θ ∈ Ioc a (a + 2 * Real.pi) := toIocMod_mem_Ioc Real.two_pi_pos a z.arg
  have hSub : z.arg - θ = k • (2 * Real.pi) := self_sub_toIocMod Real.two_pi_pos a z.arg
  have hθEq : θ = z.arg - k • (2 * Real.pi) := by linarith only [hSub]
  have hRay : unitRay θ = unitRay z.arg :=
    hθEq.symm ▸ unitRay_periodic.sub_zsmul_eq (x := z.arg) k
  exact ⟨‖z‖, norm_nonneg _, θ, ⟨hθ.1.le, hθ.2⟩, by
    rw [hRay, unitRay, Complex.real_smul, Complex.norm_mul_exp_arg_mul_I]⟩

theorem cyclic_angle_gap {n : ℕ} (hn : 2 ≤ n) (angle : Fin n → ℝ)
    (hOrd : StrictMono angle)
    (hWidth : ∀ i, angle i < angle ⟨0, by omega⟩ + 2 * Real.pi)
    (i : Fin n) : angle i < cyclicSectorEnd angle i ∧
      cyclicSectorEnd angle i < angle i + 2 * Real.pi := by
  unfold cyclicSectorEnd
  split_ifs with h
  · have hbase : angle ⟨0, by omega⟩ ≤ angle i :=
      hOrd.monotone (show 0 ≤ i.val from Nat.zero_le _)
    refine ⟨hOrd (show i.val < i.val+1 from Nat.lt_succ_self _), ?_⟩
    have hNext := hWidth ⟨i.val+1, h⟩
    linarith only [hNext, hbase]
  · have hi : (⟨0, by omega⟩ : Fin n) < i := by
      change 0 < i.val
      omega
    exact ⟨hWidth i, by linarith only [hOrd hi]⟩

/-- All actual angular gaps in the sorted vertex walk, with their own
midpoint half-corners, cover the complex plane. In particular no assumed
coverage of the vertex neighborhood is used for valence at least two. -/
theorem cyclic_midpoint_cones_cover_plane {n : ℕ} (hn : 2 ≤ n) (angle : Fin n → ℝ)
    (hOrd : StrictMono angle)
    (hWidth : ∀ i, angle i < angle ⟨0, by omega⟩ + 2 * Real.pi) :
    (⋃ i, positiveCone (unitRay (angle i)) (unitRay ((angle i + cyclicSectorEnd angle i)/2)) ∪
      positiveCone (unitRay ((angle i + cyclicSectorEnd angle i)/2))
        (unitRay (cyclicSectorEnd angle i))) = univ := by
  apply Set.eq_univ_of_forall
  intro z
  have hz : z ∈ closedAngularSector (angle ⟨0, by omega⟩) (angle ⟨0, by omega⟩ + 2*Real.pi) :=
    (full_angular_sector _).symm ▸ mem_univ z
  obtain ⟨r, hr, θ, hθ, he⟩ := hz
  obtain ⟨i, hi⟩ := exists_cyclic_angle_interval (show 0 < n by omega) angle hOrd θ hθ
  have hGap := cyclic_angle_gap hn angle hOrd hWidth i
  exact mem_iUnion.mpr ⟨i, (midpoint_cones_cover_sector hGap.1 hGap.2).symm ▸ ⟨r, hr, θ, hi, he⟩⟩

/-- The unwrapped endpoint of a cyclic gap represents the exact next
physical ray of the original finite sorted order. -/
theorem unitRay_cyclicSectorEnd {n : ℕ} (angle : Fin n → ℝ) (i : Fin n) :
    unitRay (cyclicSectorEnd angle i) = unitRay (angle (finRotate n i)) := by
  rcases n with _ | n
  · exact i.elim0
  · unfold cyclicSectorEnd
    split_ifs with h
    · have hn : i ≠ Fin.last n := by
        intro hi
        rw [hi, Fin.val_last] at h
        exact (lt_irrefl _) h
      have hNext : finRotate (n+1) i = ⟨i.val+1,h⟩ :=
        Fin.ext (coe_finRotate_of_ne_last hn)
      rw [hNext]
    · have hLast : i = Fin.last n := by
        apply Fin.ext
        rw [Fin.val_last]
        have hBound := i.isLt
        omega
      rw [hLast,finRotate_last]
      exact unitRay_periodic (angle 0)

end WP.V5.Stage1.GeodesicNeighborhood
