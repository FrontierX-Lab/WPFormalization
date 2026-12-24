module

public import Math.Analysis.Superharmonic.RadialBarrier

/-! Propagation of positivity for the actual sign of the local equation of
a nonnegative hyperbolic ground state. -/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Filter Set Metric InnerProductSpace
open scoped Topology Laplacian

namespace WP.Analysis

private def annularBarrier (c : ℂ) (R α : ℝ) (x : ℂ) : ℝ :=
  α * (reciprocalRadial c x - (R ^ 2)⁻¹)

private theorem annularBarrier_posLaplacian (c : ℂ) (R α : ℝ) (hα : 0 < α)
    {x : ℂ} (hx : x ≠ c) : 0 < Δ (annularBarrier c R α) x := by
  have hC : ContDiffAt ℝ 2 (reciprocalRadial c) x :=
    (reciprocalRadial_smooth c).contDiffAt (isClosed_singleton.isOpen_compl.mem_nhds hx)
  let g : ℂ → ℝ := reciprocalRadial c - fun _ => (R ^ 2)⁻¹
  have he : annularBarrier c R α = α • g := rfl
  have hG : ContDiffAt ℝ 2 g x := hC.sub contDiffAt_const
  rw [he, laplacian_smul α hG]
  dsimp only [g]
  rw [hC.laplacian_sub contDiffAt_const]
  simpa only [laplacian_const, Pi.sub_apply, Pi.zero_apply, sub_zero, smul_eq_mul] using
    mul_pos hα (laplacian_reciprocalRadial_pos c x hx)

private theorem annularBarrier_smooth (c : ℂ) (R α : ℝ) :
    ContDiffOn ℝ 2 (annularBarrier c R α) {c}ᶜ :=
  contDiffOn_const.mul ((reciprocalRadial_smooth c).sub contDiffOn_const)

private theorem radial_value (x c : ℂ) :
    reciprocalRadial c x = (dist x c ^ 2)⁻¹ := by
  rw [reciprocalRadial, dist_eq_norm, Complex.sq_norm]

private theorem pos_on_ball_of_pos_center (O : Set ℂ) (hO : IsOpen O) {f : ℂ → ℝ}
    (hf : ContDiffOn ℝ 2 f O) (hNonneg : ∀ z ∈ O, 0 ≤ f z)
    (hLap : ∀ z ∈ O, Δ f z ≤ 0) {c : ℂ} {R : ℝ}
    (hR : 0 < R) (hBall : closedBall c R ⊆ O) (hc : 0 < f c) {z : ℂ}
    (hz : z ∈ ball c R) : 0 < f z := by
  by_cases he : z = c
  · simpa [he] using hc
  have hzc : 0 < dist z c := dist_pos.mpr he
  have hcO : c ∈ O := hBall (mem_closedBall_self hR.le)
  have hfc : ContinuousAt f c := (hf.contDiffAt (hO.mem_nhds hcO)).continuousAt
  have hNear : {w : ℂ | f c / 2 < f w} ∈ 𝓝 c :=
    hfc.preimage_mem_nhds (Ioi_mem_nhds (by linarith only [hc]))
  obtain ⟨d,hd,hD⟩ := Metric.mem_nhds_iff.mp hNear
  let r := min (d / 2) (dist z c / 2)
  have hr : 0 < r := lt_min (half_pos hd) (half_pos hzc)
  have hrd : r < d := (min_le_left _ _).trans_lt (half_lt_self hd)
  have hrz : r < dist z c := (min_le_right _ _).trans_lt (half_lt_self hzc)
  have hzR : dist z c < R := mem_ball.mp hz
  let α := (f c / 2) * r ^ 2
  have hα : 0 < α := mul_pos (half_pos hc) (pow_pos hr _)
  let B := annularBarrier c R α
  let K := closedBall c R ∩ {x : ℂ | r ≤ dist x c}
  have hzK : z ∈ K := ⟨ball_subset_closedBall hz,hrz.le⟩
  have hK : IsCompact K := (isCompact_closedBall c R).inter_right
    (isClosed_le continuous_const (continuous_id.dist continuous_const))
  have hKO : K ⊆ O := fun _ hw => hBall hw.1
  have hKC : K ⊆ {c}ᶜ := by
    intro x hx heq
    have he' : x = c := heq
    have hle : r ≤ dist x c := hx.2
    rw [he',dist_self] at hle
    exact hr.not_ge hle
  have hEdge (w : ℂ) (hw : w ∈ K) (hEdge : dist w c = r ∨ dist w c = R) : 0 ≤ f w - B w := by
    apply sub_nonneg.mpr
    dsimp only [B,annularBarrier]
    rw [radial_value]
    rcases hEdge with hi | ho
    · rw [hi]
      have hValue : α * ((r ^ 2)⁻¹ - (R ^ 2)⁻¹) ≤ f c / 2 := by
        calc
          _ ≤ α * (r ^ 2)⁻¹ := mul_le_mul_of_nonneg_left
            (sub_le_self _ (inv_nonneg.mpr (sq_nonneg R))) hα.le
          _ = _ := by dsimp only [α]; rw [mul_assoc,mul_inv_cancel₀ (pow_ne_zero _ hr.ne'),mul_one]
      exact hValue.trans (hD (mem_ball.mpr (hi.trans_lt hrd))).le
    · simpa only [ho,sub_self,mul_zero] using hNonneg w (hKO hw)
  have hNonnegG : 0 ≤ f z - B z := by
    by_contra! hNeg
    let G := f - B
    have hCont : ContinuousOn G K := (hf.continuousOn.mono hKO).sub
      ((annularBarrier_smooth c R α).continuousOn.mono hKC)
    obtain ⟨w,hw,hwMin⟩ := hK.exists_isMinOn ⟨z,hzK⟩ hCont
    have hwNeg : G w < 0 := (hwMin hzK).trans_lt hNeg
    have hwI : w ∈ ball c R ∩ {x : ℂ | r < dist x c} := by
      refine ⟨mem_ball.mpr ?_,?_⟩
      · refine lt_of_le_of_ne hw.1 ?_
        intro h
        exact hwNeg.not_ge (hEdge w hw (Or.inr h))
      · have hInner : r ≤ dist w c := hw.2
        refine lt_of_le_of_ne hInner ?_
        intro h
        exact hwNeg.not_ge (hEdge w hw (Or.inl h.symm))
    have hOpen : IsOpen (ball c R ∩ {x : ℂ | r < dist x c}) :=
      isOpen_ball.inter (isOpen_lt continuous_const (continuous_id.dist continuous_const))
    have hLocalMin : IsLocalMin G w := by
      filter_upwards [hOpen.mem_nhds hwI] with v hv
      have hInner : r < dist v c := hv.2
      exact hwMin ⟨ball_subset_closedBall hv.1,hInner.le⟩
    let U := O ∩ {c}ᶜ
    have hU : IsOpen U := hO.inter isClosed_singleton.isOpen_compl
    have hwU : w ∈ U := ⟨hKO hw,hKC hw⟩
    have hSmoothB := annularBarrier_smooth c R α
    have hG : ContDiffOn ℝ 2 G U := (hf.mono inter_subset_left).sub (hSmoothB.mono inter_subset_right)
    have hDiff : Δ G w = Δ f w - Δ B w :=
      (hf.contDiffAt (hO.mem_nhds (hKO hw))).laplacian_sub
        (hSmoothB.contDiffAt (isClosed_singleton.isOpen_compl.mem_nhds (hKC hw)))
    have hGood := laplacian_nonneg_of_localMin U hU hG hwU hLocalMin
    rw [hDiff] at hGood
    linarith only [hGood,hLap w (hKO hw),annularBarrier_posLaplacian c R α hα (hKC hw)]
  have hPos : 0 < B z := by
    change 0 < α * _
    rw [radial_value]
    exact mul_pos hα (sub_pos.mpr
      (inv_strictAnti₀ (pow_pos hzc _) (pow_lt_pow_left₀ hzR hzc.le (by decide))))
  exact hPos.trans_le (sub_nonneg.mp hNonnegG)

/-- A continuous nonnegative eigenfunction with the superharmonic sign is
strictly positive throughout its connected Euclidean domain if nonzero. -/
theorem planar_strictly_positive_of_nonzero (O : Set ℂ) (hO : IsOpen O)
    (hConnected : IsPreconnected O) {f : ℂ → ℝ} (hf : ContDiffOn ℝ 2 f O)
    (hNonneg : ∀ z ∈ O, 0 ≤ f z) (hLap : ∀ z ∈ O, Δ f z ≤ 0)
    {c : ℂ} (hcO : c ∈ O) (hc : 0 < f c) :
    ∀ z ∈ O, 0 < f z := by
  let P := {z ∈ O | 0 < f z}
  let Z := {z ∈ O | f z = 0}
  have hP : IsOpen P := by
    apply isOpen_iff_mem_nhds.mpr
    rintro z ⟨hz,hPos⟩
    have hCont := (hf.contDiffAt (hO.mem_nhds hz)).continuousAt
    exact inter_mem (hO.mem_nhds hz) (hCont.preimage_mem_nhds (Ioi_mem_nhds hPos))
  have hZ : IsOpen Z := by
    apply Metric.isOpen_iff.mpr
    rintro z ⟨hz,hZero⟩
    obtain ⟨r,hr,hB⟩ := Metric.isOpen_iff.mp hO z hz
    refine ⟨r / 3, by positivity, ?_⟩
    intro x hx
    have hxD : dist x z < r / 3 := hx
    have hxO : x ∈ O := hB (mem_ball.mpr (by linarith))
    refine ⟨hxO,le_antisymm (le_of_not_gt ?_) (hNonneg x hxO)⟩
    intro hPx
    have hBig : closedBall x (2 * r / 3) ⊆ O := by
      intro y hy
      apply hB
      have hy' : dist y x ≤ 2 * r / 3 := hy
      exact mem_ball.mpr (by linarith only [dist_triangle y x z,hy',hxD])
    have hzSmall : z ∈ ball x (2 * r / 3) := by
      apply mem_ball.mpr
      rw [dist_comm]
      linarith
    have hPz := pos_on_ball_of_pos_center O hO hf hNonneg hLap (by positivity) hBig hPx hzSmall
    exact hPz.ne' hZero
  have hCover : O ⊆ P ∪ Z := by
    intro z hz
    rcases (hNonneg z hz).lt_or_eq with h | h
    · exact Or.inl ⟨hz,h⟩
    · exact Or.inr ⟨hz,h.symm⟩
  intro z hz
  by_contra! hn
  have hzZ : z ∈ Z := ⟨hz,le_antisymm hn (hNonneg z hz)⟩
  obtain ⟨w,_,hwP,hwZ⟩ := hConnected P Z hP hZ hCover ⟨c,hcO,hcO,hc⟩ ⟨z,hz,hzZ⟩
  exact hwP.2.ne' hwZ.2

end WP.Analysis
