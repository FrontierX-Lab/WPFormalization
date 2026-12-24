import Papers.WP.Proof.Local.PlanarSupportedPoints
/-! Uniform ring estimate for disk packings by compactness. Angular
separation of petals is encoded by their unit directions and bounded
normalized radii. Degeneration at either end of a chain propagates
until the first nonzero petal is reached. -/

noncomputable section
set_option autoImplicit false

open Set Metric
open scoped InnerProductSpace

namespace WP.V5.Spectral.PlanarCutoffs.SupportedPoints
namespace Ring

variable {n : ℕ}

private theorem collapse (p : Fin (n + 1) → ℂ) (u : Fin (n + 1) → ℝ)
    (hn : ∀ i, 0 ≤ u i)
    (hs : ∀ i j, i ≠ j → 4 * u i * u j ≤ dist (p i) (p j) ^ 2)
    (ht : ∀ i : Fin n, 4 * u i.castSucc * u i.succ = dist (p i.castSucc) (p i.succ) ^ 2)
    (he : 4 * u (Fin.last n) * u 0 = dist (p (Fin.last n)) (p 0) ^ 2)
    (hu : u 0 = 0) : ∀ i, p i = p 0 := by
  have hem : p (Fin.last n) = p 0 := by
    rw [hu, mul_zero] at he
    exact dist_eq_zero.mp (sq_eq_zero_iff.mp he.symm)
  have hstep (i : Fin n) (h : u i.castSucc = 0 ∨ u i.succ = 0) :
      p i.castSucc = p i.succ := by
    apply dist_eq_zero.mp
    apply sq_eq_zero_iff.mp
    rw [← ht]
    rcases h with h | h <;> rw [h] <;> ring
  have left (i : Fin (n + 1)) (h : ∀ j < i, u j = 0) : p i = p 0 := by
    induction i using Fin.induction with
    | zero => rfl
    | succ i ih =>
      have hi : i.castSucc < i.succ := Nat.lt_succ_self i.val
      exact (hstep i (Or.inl (h _ hi))).symm.trans (ih fun j hj => h j (hj.trans hi))
  have right (i : Fin (n + 1)) (h : ∀ j > i, u j = 0) : p i = p 0 := by
    induction i using Fin.reverseInduction with
    | last => exact hem
    | cast i ih =>
      have hi : i.castSucc < i.succ := Nat.lt_succ_self i.val
      exact (hstep i (Or.inr (h _ hi))).trans (ih fun j hj => h j (hi.trans hj))
  let A := Finset.univ.filter fun i => 0 < u i
  by_cases ha : A.Nonempty
  · let a := A.min' ha
    let b := A.max' ha
    have hpa : 0 < u a := (Finset.mem_filter.mp (A.min'_mem ha)).2
    have hpb : 0 < u b := (Finset.mem_filter.mp (A.max'_mem ha)).2
    have hl (j : Fin (n + 1)) (hj : j < a) : u j = 0 :=
      le_antisymm (le_of_not_gt fun h => hj.not_ge
        (A.min'_le _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))) (hn _)
    have hr (j : Fin (n + 1)) (hj : b < j) : u j = 0 :=
      le_antisymm (le_of_not_gt fun h => hj.not_ge
        (A.le_max' _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))) (hn _)
    have hab : a = b := by
      by_contra h
      have hdist := hs a b h
      rw [left a hl, right b hr, dist_self, zero_pow (by decide : 2 ≠ 0)] at hdist
      exact (not_le.mpr (by positivity)) hdist
    intro i
    rcases le_total i a with hi | hi
    · exact left i (fun j hj => hl j (hj.trans_le hi))
    exact right i (fun j hj => hr j ((hab.symm.le.trans hi).trans_lt hj))
  intro i
  apply left
  intro j _
  exact le_antisymm (le_of_not_gt fun h =>
    ha ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩) (hn _)

private abbrev Data (n : ℕ) :=
  (Fin (n + 1) → closedBall (0 : ℂ) 1) × (Fin (n + 1) → Icc (0 : ℝ) 1)

private def dir (a : Data n) (i : Fin (n + 1)) : ℂ := a.1 i
private def radius (a : Data n) (i : Fin (n + 1)) : ℝ := a.2 i

private def feasible (n : ℕ) : Set (Data n) :=
  {a | (∀ i j, i ≠ j → 4 * radius a i * radius a j ≤ dist (dir a i) (dir a j) ^ 2) ∧
    (∀ i : Fin n, 4 * radius a i.castSucc * radius a i.succ =
      dist (dir a i.castSucc) (dir a i.succ) ^ 2) ∧
    4 * radius a (Fin.last n) * radius a 0 = dist (dir a (Fin.last n)) (dir a 0) ^ 2 ∧
    ∃ i, 1 ≤ dist (dir a i) (dir a 0)}

private theorem feasible_compact (n : ℕ) : IsCompact (feasible n) := by
  apply IsClosed.isCompact
  unfold feasible
  simp only [ofPred_and, ofPred_forall, ofPred_exists]
  have hd (i : Fin (n + 1)) : Continuous (fun a : Data n => dir a i) := by
    unfold dir
    fun_prop
  have hr (i : Fin (n + 1)) : Continuous (fun a : Data n => radius a i) := by
    unfold radius
    fun_prop
  refine IsClosed.inter ?_ (IsClosed.inter ?_ (IsClosed.inter ?_ ?_))
  · exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ =>
      isClosed_le ((continuous_const.mul (hr i)).mul (hr j)) (((hd i).dist (hd j)).pow 2)
  · exact isClosed_iInter fun _ =>
      isClosed_eq ((continuous_const.mul (hr _)).mul (hr _)) (((hd _).dist (hd _)).pow 2)
  · exact isClosed_eq ((continuous_const.mul (hr _)).mul (hr _)) (((hd _).dist (hd _)).pow 2)
  exact isClosed_iUnion_of_finite fun _ => isClosed_le continuous_const ((hd _).dist (hd _))

private theorem fixed_size (n : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ a ∈ feasible n, c ≤ radius a 0 := by
  rcases (feasible n).eq_empty_or_nonempty with h | h
  · exact ⟨1, zero_lt_one, by simp [h]⟩
  have hc : Continuous (fun a : Data n => radius a 0) := by unfold radius; fun_prop
  obtain ⟨a, ha, hmin⟩ := (feasible_compact n).exists_isMinOn h hc.continuousOn
  refine ⟨radius a 0, ?_, fun _ hx => hmin hx⟩
  have hn (i) : 0 ≤ radius a i := (a.2 i).2.1
  obtain ⟨hs, ht, he, i, hi⟩ := ha
  refine lt_of_le_of_ne (hn 0) ?_
  intro hu
  rw [collapse (dir a) (radius a) hn hs ht he hu.symm i, dist_self] at hi
  exact one_pos.not_ge hi

private theorem bounded_size (D : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ n ≤ D, ∀ a ∈ feasible n, c ≤ radius a 0 := by
  choose f hf he using fixed_size
  obtain ⟨m, hm, hmin⟩ := (Finset.range (D + 1)).exists_min_image f
    ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩
  exact ⟨f m, hf m, fun n hn a ha =>
    (hmin n (Finset.mem_range.mpr (Nat.lt_succ_of_le hn))).trans (he n a ha)⟩

end Ring
end WP.V5.Spectral.PlanarCutoffs.SupportedPoints

namespace WP.V5.Spectral.PlanarCutoffs.SupportedPoints
namespace Ring

/-- A finite ring of petals about the disk of center o and radius R.
The last condition asks that a petal lie in the opposite closed half-plane
from the distinguished first one. Petals may include auxiliary disks. -/
def IsRing (o : ℂ) (R : ℝ) {n : ℕ} (c : Fin (n + 1) → ℂ) (r : Fin (n + 1) → ℝ) : Prop :=
  (∀ i, 0 < r i) ∧ (∀ i, dist (c i) o = R + r i) ∧
  (∀ i j, i ≠ j → r i + r j ≤ dist (c i) (c j)) ∧
  (∀ i : Fin n, r i.castSucc + r i.succ = dist (c i.castSucc) (c i.succ)) ∧
  r (Fin.last n) + r 0 = dist (c (Fin.last n)) (c 0) ∧
  ∃ i, ⟪c i - o, c 0 - o⟫_ℝ ≤ 0

private def direction (o c : ℂ) (R r : ℝ) := (R + r)⁻¹ • (c - o)

private theorem norm_direction {o c : ℂ} {R r : ℝ} (hR : 0 < R) (hr : 0 < r)
    (hc : dist c o = R + r) : ‖direction o c R r‖ = 1 := by
  rw [dist_eq_norm] at hc
  unfold direction
  rw [norm_smul, Real.norm_of_nonneg (by positivity), hc, inv_mul_cancel₀ (by positivity)]

private theorem opposite_direction {o a b : ℂ} {R r s : ℝ} (hR : 0 < R)
    (hr : 0 < r) (hs : 0 < s) (ha : dist a o = R + r) (hb : dist b o = R + s)
    (h : ⟪a - o, b - o⟫_ℝ ≤ 0) :
    1 ≤ dist (direction o a R r) (direction o b R s) := by
  refine (sq_le_sq₀ zero_le_one dist_nonneg).mp ?_
  rw [dist_eq_norm, norm_sub_sq_real, norm_direction hR hr ha, norm_direction hR hs hb]
  have hi : ⟪direction o a R r, direction o b R s⟫_ℝ ≤ 0 := by
    unfold direction
    rw [real_inner_smul_left, real_inner_smul_right]
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity)
      (mul_nonpos_of_nonneg_of_nonpos (by positivity) h)
  linarith

private theorem separation_identity {o a b : ℂ} {R r s : ℝ} (hR : 0 < R)
    (hr : 0 < r) (hs : 0 < s) (ha : dist a o = R + r) (hb : dist b o = R + s) :
    dist a b ^ 2 - (r + s) ^ 2 = (R + r) * (R + s) *
      (dist (direction o a R r) (direction o b R s) ^ 2 - 4 * (r / (R + r)) * (s / (R + s))) := by
  let x := direction o a R r
  let y := direction o b R s
  have hxy : a - b = (R + r) • x - (R + s) • y := by
    unfold x y direction
    rw [smul_inv_smul₀ (by positivity : R + r ≠ 0), smul_inv_smul₀ (by positivity : R + s ≠ 0)]
    abel
  have hx : ‖x‖ = 1 := norm_direction hR hr ha
  have hy : ‖y‖ = 1 := norm_direction hR hs hb
  change dist a b ^ 2 - (r + s) ^ 2 = (R + r) * (R + s) *
    (dist x y ^ 2 - 4 * (r / (R + r)) * (s / (R + s)))
  rw [dist_eq_norm, dist_eq_norm, hxy, norm_sub_sq_real, norm_sub_sq_real,
    norm_smul, norm_smul, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity),
    hx, hy, real_inner_smul_left, real_inner_smul_right]
  field_simp
  ring

private theorem normalized_ring {o : ℂ} {R : ℝ} (hR : 0 < R) {n : ℕ}
    {c : Fin (n + 1) → ℂ} {r : Fin (n + 1) → ℝ} (h : IsRing o R c r) :
    ∃ a ∈ feasible n, radius a 0 = r 0 / (R + r 0) := by
  obtain ⟨hr, hc, hsep, ht, he, i, hi⟩ := h
  let p (j) := direction o (c j) R (r j)
  let u (j) := r j / (R + r j)
  have hp (j) : p j ∈ closedBall (0 : ℂ) 1 := by
    rw [mem_closedBall, dist_zero_right]
    exact (norm_direction hR (hr j) (hc j)).le
  have hu (j) : u j ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (hr j).le (add_pos hR (hr j)).le,
      (div_le_one (add_pos hR (hr j))).mpr (le_add_of_nonneg_left hR.le)⟩
  let a : Data n := (fun j => ⟨p j, hp j⟩, fun j => ⟨u j, hu j⟩)
  have hid (j k) : dist (c j) (c k) ^ 2 - (r j + r k) ^ 2 =
      (R + r j) * (R + r k) * (dist (p j) (p k) ^ 2 - 4 * u j * u k) :=
    separation_identity hR (hr j) (hr k) (hc j) (hc k)
  have hmul (j k) : 0 < (R + r j) * (R + r k) :=
    mul_pos (add_pos hR (hr j)) (add_pos hR (hr k))
  have hadj (j k) (hjk : r j + r k = dist (c j) (c k)) :
      4 * u j * u k = dist (p j) (p k) ^ 2 := by
    have h := hid j k
    rw [hjk, sub_self] at h
    exact (sub_eq_zero.mp ((mul_eq_zero.mp h.symm).resolve_left (hmul j k).ne')).symm
  refine ⟨a, ⟨?_, fun j => hadj _ _ (ht j), hadj _ _ he,
    ⟨i, opposite_direction hR (hr i) (hr 0) (hc i) (hc 0) hi⟩⟩, rfl⟩
  intro j k hjk
  have h := sub_nonneg.mpr ((sq_le_sq₀ (add_pos (hr j) (hr k)).le dist_nonneg).mpr (hsep j k hjk))
  rw [hid] at h
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right h (hmul j k))

/-- Uniform ring lemma. The lower bound for the distinguished radius
relative to the center distance depends only on the petal count. -/
theorem uniform_ring_bound (D : ℕ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (o : ℂ) (R : ℝ), 0 < R →
      ∀ n ≤ D, ∀ (c : Fin (n + 1) → ℂ) (r : Fin (n + 1) → ℝ), IsRing o R c r →
        ε * (R + r 0) ≤ r 0 := by
  obtain ⟨ε, hε, hc⟩ := bounded_size D
  refine ⟨ε, hε, ?_⟩
  intro o R hR n hn c r h
  obtain ⟨a, ha, he⟩ := normalized_ring hR h
  exact (le_div_iff₀ (add_pos hR (h.1 0))).mp ((hc n hn a ha).trans_eq he)

end Ring

end WP.V5.Spectral.PlanarCutoffs.SupportedPoints

namespace WP.V5.Spectral.PlanarCutoffs.SupportedPoints

/-- A geometric disk packing. For each oriented edge one may surround
the first disk with a ring including the second disk. This allows
auxiliary tangent disks not belonging to the graph. -/
def HasRingPacking {V : Type*} (G : SimpleGraph V) (D : ℕ) : Prop :=
  ∃ (z : V → ℂ) (ρ : V → ℝ), (∀ x, 0 < ρ x) ∧
    (∀ x y, x ≠ y → ρ x + ρ y ≤ dist (z x) (z y)) ∧
    ∀ x y, G.Adj x y → ∃ n ≤ D,
      ∃ (c : Fin (n + 1) → ℂ) (r : Fin (n + 1) → ℝ),
        c 0 = z y ∧ r 0 = ρ y ∧ Ring.IsRing (z x) (ρ x) c r

/-- Separated coordinates for a graph with bounded rings. Ratios of
neighboring disk radii do not have to be given. -/
theorem layouts_of_ring_packings (D : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ (V : Type*) (G : SimpleGraph V),
      HasRingPacking G D → HasSeparatedLayout G K := by
  obtain ⟨ε, hε, h⟩ := Ring.uniform_ring_bound D
  refine ⟨ε⁻¹, inv_pos.mpr hε, ?_⟩
  intro V G hp
  obtain ⟨z, ρ, hρ, hsep, hring⟩ := hp
  refine ⟨z, ρ, hρ, (fun x y hxy => (le_add_of_nonneg_right (hρ y).le).trans (hsep x y hxy)),
    ?_⟩
  intro x y hxy
  obtain ⟨n, hn, c, r, hc, hr, hh⟩ := hring y x hxy.symm
  have hu := h (z y) (ρ y) (hρ y) n hn c r hh
  rw [← hh.2.1 0, hc, hr] at hu
  exact (le_inv_mul_iff₀ hε).mpr hu

open _root_.Classical in
/-- Uniform resistance failure estimate for the whole class of graphs
admitting a bounded ring packing. -/
theorem resistance_count_of_ring_packings (d D : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
      HasRingPacking G D → (∀ x, G.degree x ≤ d) → ∀ u : ℝ, 1 ≤ u →
      ((resistanceFailureVertices G c u).card : ENNReal) ≤
        ENNReal.ofReal (c⁻¹ * resistanceFailureRate u) * (Fintype.card V : ENNReal) := by
  obtain ⟨K, hK, hl⟩ := layouts_of_ring_packings D
  obtain ⟨c, hc, hcount⟩ := resistance_count_of_layout d K hK
  exact ⟨c, hc, fun V _ G hpack hd => hcount V G (hl V G hpack) hd⟩

end WP.V5.Spectral.PlanarCutoffs.SupportedPoints

namespace WP.V5.CuspOpening
open WP.V5.Spectral.PlanarCutoffs.SupportedPoints

open _root_.Classical in
/-- Exact finite planar resistance comparison from a pure disk packing
existence theorem. The disk hypotheses have no graph potentials or
effective resistance data. -/
theorem planar_resistance_of_ring_packings
    (h : ∀ d : ℕ, ∃ D : ℕ, ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
      HasPlanarGraphDrawing G → (∀ x, G.degree x ≤ d) → HasRingPacking G D) :
    PlanarResistanceCountComparison := by
  intro d
  obtain ⟨D, hp⟩ := h d
  obtain ⟨c, hc, hcount⟩ := resistance_count_of_ring_packings d D
  exact ⟨c, hc, fun V _ G hdraw hd => hcount V G (hp V G hdraw hd) hd⟩

end WP.V5.CuspOpening
