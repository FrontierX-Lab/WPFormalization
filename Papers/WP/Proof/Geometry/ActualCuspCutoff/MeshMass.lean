import Papers.WP.Proof.Geometry.ActualCuspCutoff.MeshMinimum
/-! Exact recovery of global vertex weights from a distance minimum. -/
noncomputable section
set_option autoImplicit false
open Real Metric Set
open scoped InnerProductSpace ComplexConjugate

namespace WP.V5.Spectral.PlanarCutoffs.Mesh

theorem coordinates {p q : ℂ} (hp : ‖p‖ ≤ 20) (hq : ‖q‖ ≤ 20)
    (hd : 1 / 1000 ≤ |det p q|) (a b : ℝ) :
    |a| ≤ 20000 * ‖a • p + b • q‖ ∧ |b| ≤ 20000 * ‖a • p + b • q‖ := by
  have h₁ := det_bound (a • p + b • q) q
  have h₂ := det_bound p (a • p + b • q)
  rw [show det (a • p + b • q) q = a * det p q by simp [det]; ring, abs_mul] at h₁
  rw [show det p (a • p + b • q) = b * det p q by simp [det]; ring, abs_mul] at h₂
  constructor
  · linarith [mul_le_mul_of_nonneg_left hd (abs_nonneg a),
      mul_le_mul_of_nonneg_left hq (norm_nonneg (a • p + b • q))]
  · linarith [mul_le_mul_of_nonneg_left hd (abs_nonneg b),
      mul_le_mul_of_nonneg_right hp (norm_nonneg (a • p + b • q))]

namespace Net

variable {X V : Type*} [MetricSpace X] {δ ε : ℝ} {F : Frame X δ ε}
variable {N : Net F V} {w : V → ℝ} {x y z : X} {i j k l : V} {s t : ℝ}

variable [Fintype V] {T S : N.Face w} {a b : V → ℝ}

namespace Mass

theorem sum_vertices (h : Mass T a) {M : Type*} [AddCommMonoid M] (g : V → M)
    (hg : ∀ i, a i = 0 → g i = 0) :
    ∑ i, g i = g (T.vertex 0) + g (T.vertex 1) + g (T.vertex 2) := by
  classical
  rw [← Finset.sum_subset (Finset.subset_univ T.set)
    (show ∀ i ∈ Finset.univ, i ∉ T.set → g i = 0 from fun i _ hi => hg _ (h.outside _ hi)),
    ← T.card_image, Finset.sum_image T.injective.injOn, Fin.sum_univ_three]

theorem total_vertices (h : Mass T a) :
    a (T.vertex 0) + a (T.vertex 1) + a (T.vertex 2) = 1 :=
  (h.sum_vertices a (fun _ h₀ => h₀)).symm.trans h.total

theorem moment_vertices (h : Mass T a) (x : X) :
    N.moment a x = a (T.vertex 0) • N.chart x (T.vertex 0) +
      a (T.vertex 1) • N.chart x (T.vertex 1) + a (T.vertex 2) • N.chart x (T.vertex 2) :=
  h.sum_vertices _ (fun i hi => by simp [hi])

theorem moment_delta (h : Mass T a) (k : Mass T b) (x : X) :
    N.moment a x - N.moment b x =
      (a (T.vertex 1) - b (T.vertex 1)) • (N.chart x (T.vertex 1) - N.chart x (T.vertex 0)) +
      (a (T.vertex 2) - b (T.vertex 2)) • (N.chart x (T.vertex 2) - N.chart x (T.vertex 0)) := by
  rw [h.moment_vertices, k.moment_vertices,
    show a (T.vertex 0) = 1 - a (T.vertex 1) - a (T.vertex 2) by linarith [h.total_vertices],
    show b (T.vertex 0) = 1 - b (T.vertex 1) - b (T.vertex 2) by linarith [k.total_vertices]]
  module

theorem coordinate_le (h : Mass T a) (k : Mass T b)
    (hw : Good w) (hx : F.d x T.center ≤ 6) :
    |a (T.vertex 1) - b (T.vertex 1)| ≤ 20000 * ‖N.moment a x - N.moment b x‖ ∧
    |a (T.vertex 2) - b (T.vertex 2)| ≤ 20000 * ‖N.moment a x - N.moment b x‖ := by
  rw [h.moment_delta k]
  exact coordinates (T.side hw hx 1 0) (T.side hw hx 2 0) (T.det hw hx) _ _

theorem moment_injective (h : Mass T a) (k : Mass T b) (hw : Good w)
    (hx : F.d x T.center ≤ 6) (he : N.moment a x = N.moment b x) : a = b := by
  have hh := h.coordinate_le k hw hx
  rw [he, sub_self, norm_zero, mul_zero, abs_nonpos_iff, abs_nonpos_iff,
    sub_eq_zero, sub_eq_zero] at hh
  ext i
  by_cases hi : i ∈ T.set
  · rcases T.cases hi with rfl | rfl | rfl
    · linarith [h.total_vertices, k.total_vertices, hh.1, hh.2]
    · exact hh.1
    · exact hh.2
  · rw [h.outside i hi, k.outside i hi]

theorem dual_identity (hm : N.moment a x = 0) (v : ℂ) (w : V → ℝ) :
    ∑ i, a i * N.plane w x v i = ∑ i, a i * N.power w x i := by
  have he : ∑ i, a i * (2 * ⟪v, N.chart x i⟫_ℝ) = 0 := by
    have hz := congrArg (fun z : ℂ => ⟪v, z⟫_ℝ) hm
    simp only [moment, inner_sum, real_inner_smul_right, inner_zero_right] at hz
    simp_rw [show ∀ i, a i * (2 * ⟪v, N.chart x i⟫_ℝ) =
      2 * (a i * ⟪v, N.chart x i⟫_ℝ) from fun i => by ring]
    rw [← Finset.mul_sum, hz, mul_zero]
  unfold plane
  simp only [mul_sub, Finset.sum_sub_distrib]
  unfold chart at he
  rw [he, sub_zero]

theorem power_minimal (h : Mass T a) (k : Mass S b)
    (hw : Good w) (hs : N.protectedSites w) (hx : F.d x T.center ≤ 6)
    (ha : N.moment a x = 0) (hb : N.moment b x = 0) :
    ∑ i, a i * N.power w x i ≤ ∑ i, b i * N.power w x i := by
  obtain ⟨v, c, hl, he⟩ := T.expose hw hs hx
  rw [← dual_identity ha v, ← dual_identity hb v]
  exact (h.upper (c := c) (fun i hi => ((he i).mpr hi).le)).trans
    (k.lower (fun i _ => hl i))

variable [CompactSpace X] [Nonempty X]

theorem minimum_injective (h : Mass T a) (k : Mass S b)
    (hw : Good w) (hs : N.protectedSites w) (he : N.minimum a = N.minimum b) : a = b := by
  let x := N.minimum a
  have ha : N.moment a x = 0 := h.balance hw
  have hb : N.moment b x = 0 := by unfold x; rw [he]; exact k.balance hw
  have ht : F.d x T.center ≤ 6 := (h.near_minimum hw).trans (by norm_num)
  have hu : F.d x S.center ≤ 6 := by
    unfold x
    rw [he]
    exact (k.near_minimum hw).trans (by norm_num)
  have eq := le_antisymm (h.power_minimal k hw hs ht ha hb)
    (k.power_minimal h hw hs hu hb ha)
  obtain ⟨v, c, hl, hv⟩ := T.expose hw hs ht
  have hm : ∑ i, b i * c = ∑ i, b i * N.plane w x v i := by
    rw [← Finset.sum_mul, k.total, one_mul, dual_identity hb v, ← eq, ← dual_identity ha v]
    exact le_antisymm (h.lower (fun i _ => hl i))
      (h.upper (fun i hi => ((hv i).mpr hi).le))
  have hout (i : V) (hi : i ∉ T.set) : b i = 0 := by
    have hle (j : V) (_ : j ∈ Finset.univ) : b j * c ≤ b j * N.plane w x v j :=
      mul_le_mul_of_nonneg_left (hl j) (k.pos j)
    have hbi := (Finset.sum_eq_sum_iff_of_le hle).mp hm i (Finset.mem_univ i)
    exact Classical.byContradiction fun h' => hi ((hv i).mp (mul_left_cancel₀ h' hbi.symm))
  exact h.moment_injective ⟨k.pos, k.total, hout⟩ hw ht (ha.trans hb.symm)

end Mass

end Net
end WP.V5.Spectral.PlanarCutoffs.Mesh
