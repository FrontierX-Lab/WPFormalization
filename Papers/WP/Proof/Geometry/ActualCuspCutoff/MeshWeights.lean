import Papers.WP.Proof.Geometry.ActualCuspCutoff.MeshCenters
/-! A surface independent power separation by choosing small site weights. -/
noncomputable section
set_option autoImplicit false
open Real Metric Set
open scoped InnerProductSpace ComplexConjugate

namespace WP.V5.Spectral.PlanarCutoffs.Mesh

theorem plane_cover : ∃ T : Finset ℂ,
    ∀ v : ℂ, ‖v‖ ≤ 6 → ∃ j : T, dist v j.val < 1 / 4 := by
  obtain ⟨t, _, ht, hc⟩ := (isCompact_closedBall (0 : ℂ) 6).finite_cover_balls
    (show (0 : ℝ) < 1 / 4 by norm_num)
  refine ⟨ht.toFinset, fun v hv => ?_⟩
  obtain ⟨a, ha⟩ := mem_iUnion.mp (hc (show v ∈ closedBall (0 : ℂ) 6 by simpa using hv))
  obtain ⟨ha, he⟩ := mem_iUnion.mp ha
  exact ⟨⟨a, ht.mem_toFinset.mpr ha⟩, he⟩

def codes := plane_cover.choose

theorem encode {v : ℂ} (hv : ‖v‖ ≤ 6) : ∃ j : codes, dist v j.val < 1 / 4 :=
  plane_cover.choose_spec v hv

def margin : ℝ := 1 / (10 ^ 24 * ((codes.card : ℝ) ^ 3 + 1))

theorem margin_pos : 0 < margin := by unfold margin; positivity

theorem margin_small : margin ≤ 1 / 10 ^ 20 := by
  unfold margin
  apply one_div_le_one_div_of_le (by norm_num)
  nlinarith [show 0 ≤ (codes.card : ℝ) ^ 3 by positivity]

namespace Net

variable {X V : Type*} [MetricSpace X] {δ ε : ℝ} {F : Frame X δ ε}
variable {N : Net F V} {w : V → ℝ} {x y z : X} {i j k l : V} {s t : ℝ}

def Forbidden (N : Net F V) (w : V → ℝ) (l i j k : V) (u : ℝ) : Prop :=
  ∃ x t, N.Cluster w x t i j k ∧ F.d x (N.site l) ≤ 3 ∧
    |F.d x (N.site l) ^ 2 - u - t| ≤ 10 ^ 11 * ε

theorem Forbidden.width (hw : Good w) {u v : ℝ}
    (h : N.Forbidden w l i j k u) (h' : N.Forbidden w l i j k v) :
    |u - v| ≤ 2000000 * (10 ^ 11 * ε) := by
  obtain ⟨x, s, hx, hl, hu⟩ := h
  obtain ⟨y, t, hy, hm, hv⟩ := h'
  have he := abs_le.mp (hx.ci.variation hy.ci)
  have ha := abs_le.mp (close.variation (w := w) (i := l) (N := N) (x := x) (y := y)
    (s := s + u - w l) (t := t + v - w l) ⟨hl, by
      unfold power
      rw [abs_le]
      constructor <;> linarith [abs_le.mp hu]⟩ ⟨hm, by
      unfold power
      rw [abs_le]
      constructor <;> linarith [abs_le.mp hv]⟩)
  rw [abs_le]
  constructor <;> linarith [hx.dist hw hy, F.positive]

theorem Cluster.index (h : N.Cluster w x t i j k) (hl : F.d x (N.site l) ≤ 3) :
    F.d (N.site l) (N.site i) ≤ 6 ∧ F.d (N.site l) (N.site j) ≤ 6 ∧
    F.d (N.site l) (N.site k) ≤ 6 := by
  have ht (a : V) (ha : F.d x (N.site a) ≤ 3) : F.d (N.site l) (N.site a) ≤ 6 := by
    apply (F.tri _ x _).trans
    rw [F.comm (N.site l)]
    linarith
  exact ⟨ht i h.ci.1, ht j h.cj.1, ht k h.ck.1⟩

theorem encode_neighbor (N : Net F V) (l : V) :
    ∃ g : {i : V // F.d (N.site l) (N.site i) ≤ 6} → codes, Function.Injective g := by
  let U := {i : V // F.d (N.site l) (N.site i) ≤ 6}
  choose g hg using fun i : U => encode (v := F.log (N.site l) (N.site i.val)) i.property
  refine ⟨g, fun a b hab => ?_⟩
  by_contra h
  have hd := F.sep (by linarith [b.property] : F.d (N.site l) (N.site b.val) ≤ 30)
    (by linarith [a.property] : F.d (N.site l) (N.site a.val) ≤ 30)
    (N.sep _ _ (fun he => h (Subtype.ext he.symm)))
  rw [← dist_eq_norm] at hd
  have ha := hg a
  rw [hab] at ha
  linarith [hg b, dist_triangle_right (F.log (N.site l) (N.site a.val))
    (F.log (N.site l) (N.site b.val)) (g b).val]

theorem choose_weight (hw : Good w) (he : ε ≤ margin) (N : Net F V) (l : V) :
    ∃ u ∈ Icc (0 : ℝ) (1 / 10000), ∀ i j k, ¬ N.Forbidden w l i j k u := by
  classical
  let A := Fin (codes.card ^ 3 + 1)
  let a : A → ℝ := fun i => i.val * (10 ^ 7 * (10 ^ 11 * ε))
  have hp := F.positive
  have ha (i : A) : a i ∈ Icc (0 : ℝ) (1 / 10000) := by
    have hi : (i.val : ℝ) < (codes.card : ℝ) ^ 3 + 1 := by exact_mod_cast i.isLt
    have hm := (le_div_iff₀ (show 0 < 10 ^ 24 * ((codes.card : ℝ) ^ 3 + 1)
      by positivity)).mp he
    unfold a
    refine ⟨by positivity, ?_⟩
    apply (mul_le_mul_of_nonneg_right hi.le (by positivity : 0 ≤ 10 ^ 7 * (10 ^ 11 * ε))).trans
    linarith
  by_contra! h
  let U := {i : V // F.d (N.site l) (N.site i) ≤ 6}
  obtain ⟨g, hg⟩ := N.encode_neighbor l
  have hb (m : A) : ∃ z : U × U × U, N.Forbidden w l z.1.val z.2.1.val z.2.2.val (a m) := by
    obtain ⟨i, j, k, x, t, h₁, h₂, h₃⟩ := h (a m) (ha m)
    obtain ⟨hi, hj, hk⟩ := h₁.index h₂
    exact ⟨(⟨i, hi⟩, ⟨j, hj⟩, ⟨k, hk⟩), x, t, h₁, h₂, h₃⟩
  choose f hf using hb
  obtain ⟨m, n, hmn, hfg⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun m : A => (g (f m).1, g (f m).2.1, g (f m).2.2)) (by
      simp only [Fintype.card_prod, Fintype.card_coe, A, Fintype.card_fin]
      rw [show codes.card * (codes.card * codes.card) = codes.card ^ 3 by ring]
      exact Nat.lt_succ_self _)
  have heq : f m = f n := by
    simp only [Prod.mk.injEq] at hfg
    exact Prod.ext (hg hfg.1) (Prod.ext (hg hfg.2.1) (hg hfg.2.2))
  have hm := hf m
  rw [heq] at hm
  have H := abs_le.mp (hm.width hw (hf n))
  unfold a at H
  have hlo (r s : A) (hrs : r.val < s.val) : (r.val : ℝ) + 1 ≤ s.val := by exact_mod_cast hrs
  have hdiff : m.val ≠ n.val := fun hu => hmn (Fin.ext hu)
  rcases lt_or_gt_of_ne hdiff with hu | hu
  · linarith [mul_le_mul_of_nonneg_right (hlo m n hu) hp.le]
  · linarith [mul_le_mul_of_nonneg_right (hlo n m hu) hp.le]

end Net
end WP.V5.Spectral.PlanarCutoffs.Mesh
