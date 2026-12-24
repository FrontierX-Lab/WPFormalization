import Papers.WP.Proof.Geometry.NativeCoherentLift.BallRayExit
import Papers.WP.Proof.Geometry.FiniteAffineHull
import Mathlib.Topology.Order.Lattice
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Topology.Order.Compact
import Papers.WP.Proof.Geometry.AffineFrontierSegments

/-! A point outside the supporting circle and strictly inside the affine
half-spaces sees the clipped disk along rays. Passing to the far endpoint
fixes every affine side and lands on the clipped boundary. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
open Set Metric

namespace WP.V5.Stage1.CoherentLift
open WP.Geometry.FiniteHalfspaces

private theorem affine_ray_value (f : ℂ →ᴬ[ℝ] ℝ) (p u : ℂ) (t : ℝ) :
    f (p + t • u) = f p + t * f.contLinear u := by
  have h := f.toAffineMap.map_vadd p (t • u)
  change f (t • u + p) = f.contLinear (t • u) + f p at h
  simpa only [add_comm p (t • u), map_smul, smul_eq_mul, add_comm (t * f.contLinear u)] using h

private theorem ray_closedBall_between (ρ : ℝ) (p u : ℂ) {l r t : ℝ}
    (hl : p + l • u ∈ closedBall (0 : ℂ) ρ) (hr : p + r • u ∈ closedBall (0 : ℂ) ρ)
    (hlt : l ≤ t) (htr : t ≤ r) : p + t • u ∈ closedBall (0 : ℂ) ρ := by
  rcases eq_or_lt_of_le (hlt.trans htr) with he | he
  · rwa [le_antisymm htr (he ▸ hlt)]
  · let a := (r - t) / (r - l)
    let b := (t - l) / (r - l)
    have hd : 0 < r - l := sub_pos.mpr he
    have ha : 0 ≤ a := div_nonneg (sub_nonneg.mpr htr) hd.le
    have hb : 0 ≤ b := div_nonneg (sub_nonneg.mpr hlt) hd.le
    have hab : a + b = 1 := by dsimp [a, b]; field_simp; ring
    have ht' : a * l + b * r = t := by dsimp [a, b]; field_simp; ring
    have h := convex_closedBall (0 : ℂ) ρ hl hr ha hb hab
    convert h using 1
    calc
      p + t • u = (a + b) • p + (a * l + b * r) • u := by rw [hab, one_smul, ht']
      _ = a • (p + l • u) + b • (p + r • u) := by module

/-- The unit direction of a nonzero ray from the external point. -/
def clippedDiskRayDirection (p x : ℂ) : ℂ := ‖x - p‖⁻¹ • (x - p)

/-- Far-ray projection onto the boundary of a clipped disk. The exact
continuous map is idempotent and fixes every genuine affine contact. -/
theorem exists_clippedDisk_ray_retraction_with_directions {ι : Type*} [Fintype ι]
    (f : ι → ℂ →ᴬ[ℝ] ℝ) {ρ : ℝ} (hρ : 0 ≤ ρ) (p : ℂ)
    (hp : p ∉ closedBall (0 : ℂ) ρ) (hStrict : ∀ i, f i p < 0) :
    let K := closedBall (0 : ℂ) ρ ∩ affineRegion f
    ∃ R : C(K, K), (∀ x : K, R (R x) = R x) ∧
      (∀ x : K, (∃ i, f i x.val = 0) → R x = x) ∧
      (∀ x : K, (R x).val ∈ sphere (0 : ℂ) ρ ∨ ∃ i, f i (R x).val = 0) ∧
      (∀ x : K, clippedDiskRayDirection p (R x).val = clippedDiskRayDirection p x.val) ∧
      ∀ (x y : K), clippedDiskRayDirection p x.val = clippedDiskRayDirection p y.val → R x = R y := by
  classical
  let K := closedBall (0 : ℂ) ρ ∩ affineRegion f
  let l (x : K) := ‖x.val - p‖
  have hne (x : K) : x.val - p ≠ 0 := sub_ne_zero.mpr fun he => hp (he ▸ x.property.1)
  have hl (x : K) : 0 < l x := norm_pos_iff.mpr (hne x)
  let u (x : K) := clippedDiskRayDirection p x.val
  have hul (x : K) : ‖u x‖ = 1 := by
    change ‖(l x)⁻¹ • (x.val - p)‖ = 1
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (hl x))]
    exact inv_mul_cancel₀ (hl x).ne'
  have hx (x : K) : p + l x • u x = x.val := by
    rw [show l x • u x = x.val - p by
      change l x • ((l x)⁻¹ • (x.val - p)) = _
      rw [smul_smul, mul_inv_cancel₀ (hl x).ne', one_smul]]
    abel
  let T (w : ℂ) := circularRayExit ρ p w
  have hBall (x : K) := circularRayExit_ge_and_mem_sphere hρ p (u x) (hul x) (l x)
    ((hx x).symm ▸ x.property.1)
  have hT (x : K) : 0 < T (u x) := (hl x).trans_le (hBall x).1
  let c (i : ι) := -f i p
  have hc (i : ι) : 0 < c i := neg_pos.mpr (hStrict i)
  let m (i : Option ι) (w : ℂ) : ℝ := match i with
    | none => (T w)⁻¹
    | some i => (f i).contLinear w / c i
  have hNonempty : (Finset.univ : Finset (Option ι)).Nonempty := ⟨none, Finset.mem_univ _⟩
  let M (w : ℂ) := Finset.univ.sup' hNonempty fun i => m i w
  have hm (i : Option ι) (w : ℂ) : m i w ≤ M w :=
    Finset.le_sup' (fun j => m j w) (Finset.mem_univ i)
  have hM (x : K) : 0 < M (u x) := (inv_pos.mpr (hT x)).trans_le (hm none (u x))
  let t (w : ℂ) := (M w)⁻¹
  have ht (x : K) : 0 < t (u x) := inv_pos.mpr (hM x)
  have hMle (x : K) : M (u x) ≤ (l x)⁻¹ := by
    apply Finset.sup'_le
    intro i _
    cases i with
    | none => exact (inv_le_inv₀ (hT x) (hl x)).mpr (hBall x).1
    | some i =>
      have he : f i p + l x * (f i).contLinear (u x) ≤ 0 := by
        rw [← affine_ray_value, hx]
        exact x.property.2 i
      change (f i).contLinear (u x) / c i ≤ (l x)⁻¹
      apply (div_le_iff₀ (hc i)).mpr
      calc
        (f i).contLinear (u x) ≤ c i / l x := (le_div_iff₀ (hl x)).mpr (by
          rw [mul_comm]
          linarith only [he, show c i = -f i p from rfl])
        _ = (l x)⁻¹ * c i := by rw [div_eq_mul_inv, mul_comm]
  have hLt (x : K) : l x ≤ t (u x) := by
    simpa only [inv_inv] using
      (inv_le_inv₀ (inv_pos.mpr (hl x)) (hM x)).mpr (hMle x)
  have hTB (x : K) : t (u x) ≤ T (u x) := by
    simpa only [inv_inv] using
      (inv_le_inv₀ (hM x) (inv_pos.mpr (hT x))).mpr (hm none (u x))
  let r (x : K) := p + t (u x) • u x
  have hR (x : K) : r x ∈ K := by
    refine ⟨ray_closedBall_between ρ p (u x) ((hx x).symm ▸ x.property.1)
      (sphere_subset_closedBall (hBall x).2) (hLt x) (hTB x), ?_⟩
    intro i
    change f i (p + t (u x) • u x) ≤ 0
    rw [affine_ray_value]
    have h := (div_le_iff₀ (hc i)).mp (hm (some i) (u x))
    have he := mul_le_mul_of_nonneg_left h (ht x).le
    have hCancel : t (u x) * M (u x) = 1 := inv_mul_cancel₀ (hM x).ne'
    rw [← mul_assoc, hCancel, one_mul] at he
    linarith only [he, show c i = -f i p from rfl]
  have hU : Continuous u := by
    have hDiff : Continuous (fun x : K => x.val - p) := continuous_subtype_val.sub continuous_const
    exact (hDiff.norm.inv₀ (fun x => (hl x).ne')).smul hDiff
  have hMcont : Continuous (fun x : K => M (u x)) := by
    apply Continuous.finset_sup'_apply hNonempty
    intro i _
    cases i with
    | none => exact ((continuous_circularRayExit ρ p).comp hU).inv₀ (fun x => (hT x).ne')
    | some i => exact (((f i).contLinear.continuous.comp hU).div_const (c i))
  have hRcont : Continuous r := continuous_const.add ((hMcont.inv₀ (fun x => (hM x).ne')).smul hU)
  let R : C(K, K) := ⟨fun x => ⟨r x, hR x⟩, hRcont.subtype_mk _⟩
  have hRray (x : K) : u (R x) = u x := by
    have hr : (R x).val - p = t (u x) • u x := by change r x - p = _; dsimp only [r]; abel
    have hl' : l (R x) = t (u x) := by
      change ‖(R x).val - p‖ = _
      rw [hr, norm_smul, hul, mul_one, Real.norm_eq_abs, abs_of_pos (ht x)]
    change (l (R x))⁻¹ • ((R x).val - p) = _
    rw [hl', hr, smul_smul, inv_mul_cancel₀ (ht x).ne', one_smul]
  refine ⟨R, ?_, ?_, ?_, hRray, ?_⟩
  · intro x
    apply Subtype.ext
    change p + t (u (R x)) • u (R x) = p + t (u x) • u x
    rw [hRray]
  · rintro x ⟨i, hi⟩
    have hLin : l x * (f i).contLinear (u x) = c i := by
      rw [← hx x, affine_ray_value] at hi
      linarith only [hi, show c i = -f i p from rfl]
    have hMi : m (some i) (u x) = (l x)⁻¹ := by
      change (f i).contLinear (u x) / c i = (l x)⁻¹
      apply (div_eq_iff (hc i).ne').mpr
      calc
        (f i).contLinear (u x) = c i / l x := (eq_div_iff (hl x).ne').mpr (by
          rw [mul_comm]; exact hLin)
        _ = (l x)⁻¹ * c i := by rw [div_eq_mul_inv, mul_comm]
    have he : M (u x) = (l x)⁻¹ := le_antisymm (hMle x)
      (hMi ▸ hm (some i) (u x))
    apply Subtype.ext
    change p + (M (u x))⁻¹ • u x = x.val
    rw [he, inv_inv, hx]
  · intro x
    obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' hNonempty (fun i => m i (u x))
    change M (u x) = m i (u x) at hi
    cases i with
    | none =>
      left
      change p + (M (u x))⁻¹ • u x ∈ sphere (0 : ℂ) ρ
      rw [hi, show m none (u x) = (T (u x))⁻¹ from rfl, inv_inv]
      exact (hBall x).2
    | some i =>
      right
      refine ⟨i, ?_⟩
      change f i (p + t (u x) • u x) = 0
      rw [affine_ray_value]
      have hC : M (u x) * c i = (f i).contLinear (u x) := by
        rw [hi]
        exact div_mul_cancel₀ _ (hc i).ne'
      rw [← hC, ← mul_assoc, show t (u x) * M (u x) = 1 from inv_mul_cancel₀ (hM x).ne', one_mul]
      exact add_neg_cancel (f i p)

  · intro x y hxy
    apply Subtype.ext
    change p + t (u x) • u x = p + t (u y) • u y
    change u x = u y at hxy
    rw [hxy]

#print axioms exists_clippedDisk_ray_retraction_with_directions

/-- Far-ray projection onto the boundary of a clipped disk. The exact
continuous map is idempotent and fixes every genuine affine contact. -/
theorem exists_clippedDisk_ray_retraction {ι : Type*} [Fintype ι]
    (f : ι → ℂ →ᴬ[ℝ] ℝ) {ρ : ℝ} (hρ : 0 ≤ ρ) (p : ℂ)
    (hp : p ∉ closedBall (0 : ℂ) ρ) (hStrict : ∀ i, f i p < 0) :
    let K := closedBall (0 : ℂ) ρ ∩ affineRegion f
    ∃ R : C(K, K), (∀ x : K, R (R x) = R x) ∧
      (∀ x : K, (∃ i, f i x.val = 0) → R x = x) ∧
      (∀ x : K, (R x).val ∈ sphere (0 : ℂ) ρ ∨ ∃ i, f i (R x).val = 0) := by
  obtain ⟨R,hId,hFix,hEnd,_,_⟩ := exists_clippedDisk_ray_retraction_with_directions f hρ p hp hStrict
  exact ⟨R,hId,hFix,hEnd⟩

end WP.V5.Stage1.CoherentLift

/-! A single real affine slope parametrizes the rays from an external
point that meet a centered Euclidean disk. -/

noncomputable section
set_option autoImplicit false
open Set Metric

namespace WP.V5.Stage1.CoherentLift

/-- Slope in the coordinates whose positive horizontal direction is the
fixed external point. -/
def exteriorRaySlope (p x : ℂ) : ℝ := ((x - p) / p).im / ((x - p) / p).re

private theorem exteriorRay_re_neg {ρ : ℝ} (hρ : 0 ≤ ρ) {p x : ℂ}
    (hp : p ∉ closedBall (0 : ℂ) ρ) (hx : x ∈ closedBall (0 : ℂ) ρ) :
    ((x - p) / p).re < 0 := by
  have hP : ρ < ‖p‖ := lt_of_not_ge fun h => hp (by simpa only [mem_closedBall, dist_zero_right] using h)
  have hX : ‖x‖ ≤ ρ := by simpa only [mem_closedBall, dist_zero_right] using hx
  have hPos : 0 < ‖p‖ := hρ.trans_lt hP
  rw [sub_div, div_self (norm_pos_iff.mp hPos), Complex.sub_re, Complex.one_re]
  refine sub_neg.mpr ((Complex.re_le_norm _).trans_lt ?_)
  rw [norm_div, div_lt_one hPos]
  exact hX.trans_lt hP

theorem continuousOn_exteriorRaySlope {ρ : ℝ} (hρ : 0 ≤ ρ) {p : ℂ}
    (hp : p ∉ closedBall (0 : ℂ) ρ) : ContinuousOn (exteriorRaySlope p) (closedBall 0 ρ) := by
  have h : Continuous (fun x => (x - p) / p) := (continuous_id.sub continuous_const).div_const p
  exact ((Complex.continuous_im.comp h).continuousOn).div ((Complex.continuous_re.comp h).continuousOn)
    (fun x hx => (exteriorRay_re_neg hρ hp hx).ne)

/-- Two points of the disk with equal slope are on precisely the same
positive ray from the actual exterior point. -/
theorem exists_pos_smul_of_exteriorRaySlope_eq {ρ : ℝ} (hρ : 0 ≤ ρ) {p x y : ℂ}
    (hp : p ∉ closedBall (0 : ℂ) ρ) (hx : x ∈ closedBall (0 : ℂ) ρ)
    (hy : y ∈ closedBall (0 : ℂ) ρ) (he : exteriorRaySlope p x = exteriorRaySlope p y) :
    ∃ s : ℝ, 0 < s ∧ y - p = s • (x - p) := by
  have hp' : p ≠ 0 := by
    intro h; subst p; exact hp (mem_closedBall_self hρ)
  let a := (x - p) / p
  let b := (y - p) / p
  have ha : a.re < 0 := exteriorRay_re_neg hρ hp hx
  have hb : b.re < 0 := exteriorRay_re_neg hρ hp hy
  let s := b.re / a.re
  have hs : 0 < s := div_pos_of_neg_of_neg hb ha
  have hS : s * a.re = b.re := div_mul_cancel₀ _ ha.ne
  have hcross : a.im * b.re = b.im * a.re := (div_eq_div_iff ha.ne hb.ne).mp he
  have hB : b = s • a := by
    apply Complex.ext
    · simpa only [Complex.smul_re, smul_eq_mul] using hS.symm
    · rw [Complex.smul_im, smul_eq_mul]
      dsimp only [s]
      rw [div_mul_eq_mul_div]
      apply (eq_div_iff ha.ne).mpr
      simpa only [mul_comm b.re a.im] using hcross.symm
  refine ⟨s, hs, ?_⟩
  calc
    y - p = b * p := (div_mul_cancel₀ _ hp').symm
    _ = (s • a) * p := by rw [hB]
    _ = s • (a * p) := by rw [Complex.real_smul, mul_assoc, Complex.real_smul]
    _ = s • (x - p) := by rw [div_mul_cancel₀ _ hp']

#print axioms exists_pos_smul_of_exteriorRaySlope_eq

end WP.V5.Stage1.CoherentLift

/-! The far boundary of a clipped disk is parametrized by its actual real
exterior slopes, whose image is a closed interval. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Metric Topology

namespace WP.V5.Stage1.CoherentLift
open WP.Geometry.FiniteHalfspaces WP.Geometry.PlanarFaces

private theorem direction_eq_of_positive_smul {p x y : ℂ} {s : ℝ} (hs : 0 < s)
    (hx : x - p ≠ 0) (he : y - p = s • (x - p)) :
    clippedDiskRayDirection p y = clippedDiskRayDirection p x := by
  have hX := norm_pos_iff.mpr hx
  unfold clippedDiskRayDirection
  rw [he, norm_smul, Real.norm_eq_abs, abs_of_pos hs, smul_smul]
  congr 1
  field_simp [hs.ne',hX.ne']

/-- The image of the actual far-ray retraction has a homeomorphism with
one closed interval, using the real slopes from the given external point. -/
theorem exists_clippedDisk_ray_retraction_with_interval {ι : Type*} [Fintype ι]
    (f : ι → ℂ →ᴬ[ℝ] ℝ) {ρ : ℝ} (hρ : 0 ≤ ρ) (p : ℂ)
    (hp : p ∉ closedBall (0 : ℂ) ρ) (hStrict : ∀ i, f i p < 0)
    (hNE : (closedBall (0 : ℂ) ρ ∩ affineRegion f).Nonempty) :
    let K := closedBall (0 : ℂ) ρ ∩ affineRegion f
    ∃ R : C(K, K), (∀ x : K, R (R x) = R x) ∧
      (∀ x : K, (∃ i, f i x.val = 0) → R x = x) ∧
      (∀ x : K, (R x).val ∈ sphere (0 : ℂ) ρ ∨ ∃ i, f i (R x).val = 0) ∧
      ∃ a b : ℝ, ∃ E : range R ≃ₜ Icc a b,
        ∀ x : range R, (E x).val = exteriorRaySlope p x.val.val := by
  classical
  let K := closedBall (0 : ℂ) ρ ∩ affineRegion f
  let _ : Nonempty K := hNE.to_subtype
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp
    ((isCompact_closedBall (0 : ℂ) ρ).of_isClosed_subset
      (isClosed_closedBall.inter (isClosed_affineRegion f)) inter_subset_left)
  let _ : PreconnectedSpace K := isPreconnected_iff_preconnectedSpace.mp
    ((convex_closedBall (0 : ℂ) ρ).inter (convex_affineRegion f)).isPreconnected
  obtain ⟨R, hId, hFix, hEnd, _, hRay⟩ := exists_clippedDisk_ray_retraction_with_directions f hρ p hp hStrict
  refine ⟨R, hId, hFix, hEnd, ?_⟩
  let param (x : K) := exteriorRaySlope p (R x).val
  have hParam : Continuous param := (continuousOn_exteriorRaySlope hρ hp).comp_continuous
    (continuous_subtype_val.comp R.continuous) (fun x => (R x).property.1)
  let T := range param
  have hT : IsCompact T := isCompact_range hParam
  have hTC : IsPreconnected T := isPreconnected_range hParam
  have hTN : T.Nonempty := range_nonempty _
  obtain ⟨a, ha⟩ := hT.exists_isLeast hTN
  obtain ⟨b, hb⟩ := hT.exists_isGreatest hTN
  have hI : T = Icc a b := Set.Subset.antisymm (fun x hx => ⟨ha.2 hx, hb.2 hx⟩)
    (hTC.ordConnected.out ha.1 hb.1)
  let _ : CompactSpace (range R) := isCompact_iff_compactSpace.mp (isCompact_range R.continuous)
  let direction (x : range R) : Icc a b := ⟨exteriorRaySlope p x.val.val, by
    rw [← hI]
    obtain ⟨y, hy⟩ := x.property
    exact ⟨y, congrArg (fun z : K => exteriorRaySlope p z.val) hy⟩⟩
  have hDirCont : Continuous direction := ((continuousOn_exteriorRaySlope hρ hp).comp_continuous
    (continuous_subtype_val.comp continuous_subtype_val) (fun x : range R => x.val.property.1)).subtype_mk _
  have hInj : Function.Injective direction := by
    intro x y hxy
    have he : exteriorRaySlope p x.val.val = exteriorRaySlope p y.val.val := congrArg Subtype.val hxy
    obtain ⟨s, hs, he'⟩ := exists_pos_smul_of_exteriorRaySlope_eq hρ hp x.val.property.1 y.val.property.1 he
    have hnx : x.val.val - p ≠ 0 := sub_ne_zero.mpr fun h => hp (h ▸ x.val.property.1)
    have hdirs := direction_eq_of_positive_smul hs hnx he'
    have hR := hRay y.val x.val hdirs
    obtain ⟨x', hx⟩ := x.property
    obtain ⟨y', hy⟩ := y.property
    apply Subtype.ext
    exact (hx ▸ hId x').symm.trans (hR.symm.trans (hy ▸ hId y'))
  have hSurj : Function.Surjective direction := by
    intro t
    have ht : t.val ∈ T := hI.symm ▸ t.property
    obtain ⟨x, hx⟩ := ht
    exact ⟨⟨R x, mem_range_self x⟩, Subtype.ext hx⟩
  exact ⟨a, b, (isHomeomorph_iff_continuous_bijective.mpr ⟨hDirCont, hInj, hSurj⟩).homeomorph direction,
    fun _ => rfl⟩

#print axioms exists_clippedDisk_ray_retraction_with_interval

end WP.V5.Stage1.CoherentLift
