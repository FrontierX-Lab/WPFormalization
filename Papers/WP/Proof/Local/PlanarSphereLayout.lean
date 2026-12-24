import Papers.WP.Proof.Local.PlanarSphereChart
import Papers.WP.Proof.Local.PlanarSupportedPoints
/-! A uniformly separated layout of the one-skeleton on a sphere with a
smooth realization. A face center is used as puncture and all paths run
along the original edges. -/

noncomputable section
set_option autoImplicit false
open Set Filter Metric MeasureTheory
open scoped ENNReal Topology Manifold ContDiff

namespace WP.V5.Spectral.PlanarCutoffs.LocalDistortion
open WP.V5.MeasuredGeometry WP.V5.Geometry.ConformalNormal
open WP.V5.CuspOpening
open private pointOfWeights referenceBarycentric_pointOfWeights
  from Papers.WP.Proof.Geometry.ActualCuspCutoff.SphericalTriangleGraph

variable {X : ProperPointedMeasured} {A L : NNReal} {D : ℝ}
    (T : ClosedSurfaceTriangulation X A L D)

private def vertex (x : T.Vertex) : X :=
  realizedTriangleVertex T.vertices T.homeomorph T.vertexCover x

private def coordinate (v : T.Vertex) (x : X) : ℝ := (T.homeomorph.symm x).val v

open _root_.Classical in
private lemma coordinate_vertex (v x : T.Vertex) :
    coordinate T v (vertex T x) = if x = v then 1 else 0 := by
  unfold coordinate vertex realizedTriangleVertex
  rw [Homeomorph.symm_apply_apply]

private lemma vertex_injective : Function.Injective (vertex T) := by
  intro x y h
  have hh := congrArg (coordinate T x) h
  by_contra hn
  simp [coordinate_vertex, Ne.symm hn] at hh

private lemma binary_slope (a b c : ℝ) (ha : a = 0 ∨ a = 1)
    (hb : b = 0 ∨ b = 1) (hc : c = 0 ∨ c = 1) :
    (Real.sqrt (affineTriangleSlopeSq a b c)).toNNReal ≤ 3 := by
  apply (Real.toNNReal_le_iff_le_coe.mpr _)
  rw [NNReal.coe_ofNat]
  apply Real.sqrt_le_iff.mpr
  refine ⟨by norm_num, ?_⟩
  rw [affineTriangleSlopeSq, div_pow, Real.sq_sqrt (by norm_num)]
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
    rcases hc with rfl | rfl <;> norm_num

private lemma coordinate_lipschitz
    (hseg : ∀ x y : X, ∃ γ : ℝ → X, IsN1MinimizingSegment x y γ)
    (v : T.Vertex) : LipschitzWith (A * 3) (coordinate T v) := by
  classical
  let _ := T.faceFinite
  let _ := T.vertexFinite
  let e := realizedTriangleFace T.vertices T.homeomorph
  let f (x : T.Vertex) : ℝ := if x = v then 1 else 0
  have hwhole := realized_triangle_faces_cover T.vertices T.homeomorph
  obtain ⟨u, hu, hL⟩ := exists_glued_affine_face_interpolant e T.vertices f hwhole
    (fun _ _ _ _ h => realized_triangles_match_barycentric _ _ h) A T.inverseDist
  have he : coordinate T v = u := by
    funext x
    have hx : x ∈ ⋃ i, range (e i) := hwhole.symm ▸ mem_univ _
    obtain ⟨i, p, rfl⟩ := mem_iUnion.mp hx
    rw [hu, affine_eq_sum_barycentric (fun j => f (T.vertices i j))]
    unfold coordinate e realizedTriangleFace
    rw [Homeomorph.symm_apply_apply]
    simp [faceVertexWeight, f]
  rw [he]
  have hf (x : T.Vertex) : f x = 0 ∨ f x = 1 := by unfold f; split <;> simp
  refine lipschitz_of_finite_closed_geodesic_cover _
    (realized_triangle_face_closed _ _) hwhole u _ ?_ ?_
  · intro i
    exact (hL i).weaken (mul_le_mul' le_rfl (binary_slope _ _ _ (hf _) (hf _) (hf _)))
  intro a b
  obtain ⟨γ, hγ, h0, h1, hd⟩ := hseg a b
  exact ⟨γ, hγ, h0, h1, fun s hs t ht => (hd s hs t ht).le⟩

open _root_.Classical in
private lemma choose_puncture :
    ∃ c : X, ∀ a b : T.Vertex, ∃ v : T.Vertex,
      v ≠ a ∧ v ≠ b ∧ coordinate T v c = 1 / 3 := by
  obtain ⟨i, _, _⟩ := mem_iUnion.mp (T.homeomorph.symm X.root).property
  let mid := pointOfWeights (fun _ => 1 / 3) (fun _ => by norm_num) (by simp)
  refine ⟨realizedTriangleFace T.vertices T.homeomorph i mid, ?_⟩
  intro a b
  have hne : ∃ j : Fin 3, T.vertices i j ∉ ({a, b} : Finset T.Vertex) := by
    by_contra! h
    have hle := Finset.card_le_card
      (show Finset.univ.image (T.vertices i) ⊆ ({a, b} : Finset T.Vertex) by
        intro x hx
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx
        exact h j)
    rw [Finset.card_image_of_injective _ (T.vertexDistinct i), Finset.card_univ,
      Fintype.card_fin] at hle
    have hh := hle.trans (Finset.card_insert_le _ _)
    simp at hh
  obtain ⟨j, hj⟩ := hne
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
  refine ⟨T.vertices i j, hj.1, hj.2, ?_⟩
  unfold coordinate realizedTriangleFace
  rw [Homeomorph.symm_apply_apply]
  simp [faceVertexWeight, (T.vertexDistinct i).eq_iff, mid, referenceBarycentric_pointOfWeights]

private lemma edge_path (x y : T.Vertex) (hxy : (triangleOneSkeleton T.vertices).Adj x y) :
    ∃ γ : Icc (0 : ℝ) 1 → X, γ ⟨0, by simp⟩ = vertex T x ∧
      γ ⟨1, by simp⟩ = vertex T y ∧
      (∀ t v, v ≠ x → v ≠ y → coordinate T v (γ t) = 0) ∧
      ∀ s t, dist (γ s) (γ t) ≤ (L : ℝ) * ((A : ℝ) * D) * |s.val - t.val| := by
  obtain ⟨_, i, a, b, rfl, rfl⟩ := hxy
  let q (t : Icc (0 : ℝ) 1) (j : Fin 3) : ℝ :=
    (1 - t.val) * (if j = a then 1 else 0) + t.val * (if j = b then 1 else 0)
  have hq (t j) : 0 ≤ q t j := by
    unfold q
    have h₁ := sub_nonneg.mpr t.property.2
    have h₂ := t.property.1
    split_ifs <;> positivity
  have hsum (t) : ∑ j, q t j = 1 := by
    simp [q, Finset.sum_add_distrib]
  let p (t) := pointOfWeights (q t) (hq t) (hsum t)
  let u : Icc (0 : ℝ) 1 := ⟨0, by simp⟩
  let v : Icc (0 : ℝ) 1 := ⟨1, by simp⟩
  let γ := realizedTriangleFace T.vertices T.homeomorph i ∘ p
  refine ⟨γ, ?_, ?_, ?_, ?_⟩
  · unfold γ Function.comp p realizedTriangleFace vertex realizedTriangleVertex
    apply congrArg T.homeomorph
    apply Subtype.ext
    funext w
    simp only [faceVertexWeight, referenceBarycentric_pointOfWeights]
    rw [Finset.sum_eq_single a]
    · simp [q]
    · intro j _ h; simp [q, h]
    · simp [q]
  · unfold γ Function.comp p realizedTriangleFace vertex realizedTriangleVertex
    apply congrArg T.homeomorph
    apply Subtype.ext
    funext w
    simp only [faceVertexWeight, referenceBarycentric_pointOfWeights]
    rw [Finset.sum_eq_single b]
    · simp [q]
    · intro j _ h; simp [q, h]
    · simp [q]
  · intro t w ha hb
    unfold coordinate γ Function.comp realizedTriangleFace
    rw [Homeomorph.symm_apply_apply]
    change faceVertexWeight _ _ _ = 0
    unfold faceVertexWeight
    refine Finset.sum_eq_zero fun j _ => ?_
    split
    · rename_i hj
      have hj₁ : j ≠ a := fun h => ha (hj.symm.trans (congrArg _ h))
      have hj₂ : j ≠ b := fun h => hb (hj.symm.trans (congrArg _ h))
      rw [show p t = pointOfWeights (q t) _ _ from rfl, referenceBarycentric_pointOfWeights]
      simp [q, hj₁, hj₂]
    · rfl
  · intro s t
    have he : (p s).val - (p t).val = (s.val - t.val) • ((p v).val - (p u).val) := by
      ext <;> simp only [p, pointOfWeights, q, u, v, Prod.fst_sub, Prod.snd_sub,
        Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring
    have hl := (T.inverseDist i (p v) (p u)).trans
      (mul_le_mul_of_nonneg_left (T.diameterLe i _ _) A.coe_nonneg)
    apply (T.forwardDist i (p s) (p t)).trans
    rw [he, map_smul, norm_smul, Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hl (abs_nonneg _))
      L.coe_nonneg).trans_eq (by ring)

private lemma compare_chain {δ B C : ℝ} (hB : 1 ≤ B)
    {N : ℕ} (hN : 0 < N) (hb : C / (N : ℝ) < δ)
    (f : X → ℂ) (p : X) (γ : Icc (0 : ℝ) 1 → X)
    (hγ : ∀ s t, dist (γ s) (γ t) ≤ C * |s.val - t.val|)
    (hstep : ∀ t y, dist y (γ t) < δ →
      dist (f y) (f (γ t)) ≤ B * dist (f p) (f (γ t))) :
    dist (f (γ ⟨0, by simp⟩)) (f (γ ⟨1, by simp⟩)) ≤
      ((B + 1) ^ N + 1) * dist (f (γ ⟨0, by simp⟩)) (f p) := by
  have hN' : 0 < (N : ℝ) := by exact_mod_cast hN
  let t (k : ℕ) (hk : k ≤ N) : Icc (0 : ℝ) 1 :=
    ⟨k / (N : ℝ), by positivity, (div_le_one hN').mpr (by exact_mod_cast hk)⟩
  let q := f (γ ⟨0, by simp⟩)
  have hsub : ∀ k, ∀ hk : k ≤ N,
      dist (f (γ (t k hk))) (f p) ≤ (B + 1) ^ k * dist q (f p) := by
    intro k
    induction k with
    | zero =>
      intro hk
      simp [t, q]
    | succ k ih =>
      intro hk
      have hl := (Nat.le_succ k).trans hk
      have hdist : dist (γ (t (k + 1) hk)) (γ (t k hl)) < δ := by
        refine (hγ _ _).trans_lt ?_
        have ht : (t (k + 1) hk).val - (t k hl).val = 1 / N := by
          simp only [t, Nat.cast_add, Nat.cast_one]
          ring
        rw [ht, abs_of_pos (by positivity), ← mul_div_assoc, mul_one]
        exact hb
      have hh := hstep (t k hl) _ hdist
      rw [dist_comm (f p)] at hh
      calc
        _ ≤ _ := dist_triangle _ (f (γ (t k hl))) _
        _ ≤ (B + 1) * dist (f (γ (t k hl))) (f p) := by linarith
        _ ≤ _ := (mul_le_mul_of_nonneg_left (ih hl) (by linarith : 0 ≤ B + 1)).trans_eq
          (by rw [pow_succ]; ring)
  have h := hsub N le_rfl
  have he : t N le_rfl = ⟨1, by simp⟩ := Subtype.ext (div_self hN'.ne')
  rw [he, dist_comm] at h
  refine (dist_triangle _ (f p) _).trans ?_
  unfold q at h
  linarith

private lemma uniform_edge_ratio {δ B : ℝ} (hB : 1 ≤ B)
    (hA : 0 < A) (hsize : (A : ℝ) * 3 * (3 * δ) ≤ 1 / 3)
    (hseg : ∀ x y : X, ∃ γ : ℝ → X, IsN1MinimizingSegment x y γ)
    (c : X) (hc : ∀ a b : T.Vertex, ∃ v : T.Vertex,
      v ≠ a ∧ v ≠ b ∧ coordinate T v c = 1 / 3)
    (f : X → ℂ) (hf : InjOn f {c}ᶜ)
    (hstep : ∀ o y p : X, p ≠ c → 3 * δ ≤ dist c o → 3 * δ ≤ dist p o → dist y o < δ →
      dist (f y) (f o) ≤ B * dist (f p) (f o))
    {N : ℕ} (hN : 0 < N) (hb : (L : ℝ) * ((A : ℝ) * D) / N < δ) :
    Function.Injective (f ∘ vertex T) ∧
      ∀ x y p, (triangleOneSkeleton T.vertices).Adj x y → x ≠ p →
        dist (f (vertex T x)) (f (vertex T y)) ≤
          ((B + 1) ^ N + 1) * dist (f (vertex T x)) (f (vertex T p)) := by
  have hvc (x) : vertex T x ≠ c := by
    obtain ⟨v, hv, _, he⟩ := hc x x
    intro hx
    rw [← hx, coordinate_vertex, ite_eq_right hv.symm] at he
    norm_num at he
  refine ⟨fun x y he => vertex_injective T (hf (hvc x) (hvc y) he), ?_⟩
  intro x y p hxy hxp
  by_cases hyp : y = p
  · subst p
    exact le_mul_of_one_le_left dist_nonneg (by
      have : 0 ≤ (B + 1) ^ N := pow_nonneg (by linarith) _
      linarith)
  obtain ⟨γ, h₀, h₁, hγ, hLip⟩ := edge_path T x y hxy
  have hdist (t : Icc (0 : ℝ) 1) (w : X) (v : T.Vertex) (hx : v ≠ x) (hy : v ≠ y)
      (hw : 1 / 3 ≤ coordinate T v w) : 3 * δ ≤ dist w (γ t) := by
    have hh := (coordinate_lipschitz T hseg v).dist_le_mul w (γ t)
    rw [hγ t v hx hy, Real.dist_eq, sub_zero, NNReal.coe_mul, NNReal.coe_ofNat] at hh
    have ha : 0 < (A : ℝ) := hA
    exact le_of_mul_le_mul_left (hsize.trans (hw.trans ((le_abs_self _).trans hh)))
      (by positivity)
  rw [← h₀, ← h₁]
  refine compare_chain hB hN hb f (vertex T p) γ hLip ?_
  intro t z hz
  obtain ⟨v, hvx, hvy, he⟩ := hc x y
  refine hstep _ z _ (hvc p) (hdist t c v hvx hvy he.ge)
    (hdist t (vertex T p) p hxp.symm (Ne.symm hyp) ?_) hz
  norm_num [coordinate_vertex]

private lemma nearest_radius {V : Type} [Finite V] {z : V → ℂ} (hz : Function.Injective z)
    {G : SimpleGraph V} {C : ℝ} (hr : ∀ x y p, G.Adj x y → x ≠ p →
      dist (z x) (z y) ≤ C * dist (z x) (z p)) :
    ∃ ρ : V → ℝ, (∀ x, 0 < ρ x) ∧ (∀ x y, x ≠ y → ρ x ≤ dist (z x) (z y)) ∧
      (∀ x y, G.Adj x y → dist (z x) (z y) ≤ C * ρ x) := by
  let _ := Fintype.ofFinite V
  classical
  have hρ (x : V) : ∃ r : ℝ, 0 < r ∧ (∀ y, x ≠ y → r ≤ dist (z x) (z y)) ∧
      (∀ y, G.Adj x y → dist (z x) (z y) ≤ C * r) := by
    by_cases h : (Finset.univ.erase x).Nonempty
    · obtain ⟨p, hp, hm⟩ := Finset.exists_min_image _ (fun y => dist (z x) (z y)) h
      have hxp := (Finset.mem_erase.mp hp).1.symm
      exact ⟨_, dist_pos.mpr (hz.ne hxp),
        fun y hxy => hm y (Finset.mem_erase.mpr ⟨hxy.symm, Finset.mem_univ _⟩),
        fun y hxy => hr x y p hxy hxp⟩
    have he (y : V) (hy : x ≠ y) : False :=
      h ⟨y, Finset.mem_erase.mpr ⟨hy.symm, Finset.mem_univ _⟩⟩
    exact ⟨1, one_pos, fun y hy => (he y hy).elim, fun y hy => (he y hy.ne).elim⟩
  choose ρ hp ha hb using hρ
  exact ⟨ρ, hp, ha, hb⟩

private lemma choose_step_size (A : NNReal) (K ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ 3 * δ < ε ∧ K * (2 * δ) ^ 2 ≤ 1 / 4 ∧
      (A : ℝ) * 3 * (3 * δ) ≤ 1 / 3 := by
  have h₁ : ∀ᶠ δ : ℝ in 𝓝[>] 0, 3 * δ < ε :=
    (show Continuous (fun δ : ℝ => 3 * δ) by fun_prop).continuousAt.continuousWithinAt
      (gt_mem_nhds (by simpa using hε : 3 * (0 : ℝ) < ε))
  have h₂ : ∀ᶠ δ : ℝ in 𝓝[>] 0, K * (2 * δ) ^ 2 < 1 / 4 :=
    (show Continuous (fun δ : ℝ => K * (2 * δ) ^ 2) by fun_prop).continuousAt.continuousWithinAt
      (gt_mem_nhds (by norm_num : K * (2 * (0 : ℝ)) ^ 2 < 1 / 4))
  have h₃ : ∀ᶠ δ : ℝ in 𝓝[>] 0, (A : ℝ) * 3 * (3 * δ) < 1 / 3 :=
    (show Continuous (fun δ : ℝ => (A : ℝ) * 3 * (3 * δ)) by fun_prop).continuousAt
      |>.continuousWithinAt
      (gt_mem_nhds (by norm_num : (A : ℝ) * 3 * (3 * (0 : ℝ)) < 1 / 3))
  have h₀ : ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < δ := self_mem_nhdsWithin
  obtain ⟨δ, hδ, hδ₁, hδ₂, hδ₃⟩ := (h₀.and
    (h₁.and (h₂.and h₃))).exists
  exact ⟨δ, hδ, hδ₁, hδ₂.le, hδ₃.le⟩

open SupportedPoints

/-- The actual metric and uniform normal data yield a separated plane
layout for every admissible mesh with fixed bilipschitz constants. -/
theorem sphere_separated_layout (A L : NNReal) (D K ε : ℝ)
    (hA : 0 < A) (hK : 0 ≤ K) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (X : ProperPointedMeasured) (g : SmoothRealization X),
      Nonempty (X ≃ₜ WP.Topology.StandardOrientable.model 0 0) →
      (letI := g.charts
       ∀ i z, z ∈ (g.atlas.chart i).target → |localCurvature g.weight i z| ≤ K) →
      (letI := g.charts; ENNReal.ofReal ε ≤ globalInjectivityRadius g.weight) →
      (∀ x y : X, ∃ γ : ℝ → X, IsN1MinimizingSegment x y γ) →
      ∀ T : ClosedSurfaceTriangulation X A L D,
        HasSeparatedLayout (triangleOneSkeleton T.vertices) C := by
  obtain ⟨δ, hδ, he, hsmall, hsize⟩ := choose_step_size A K ε hε
  obtain ⟨B, hB, hstep⟩ := sphere_chart_local_bound
  obtain ⟨N, hN⟩ := exists_nat_gt (max 0 ((L : ℝ) * ((A : ℝ) * D) / δ))
  have hN' := (max_lt_iff.mp hN).1
  have hb : (L : ℝ) * ((A : ℝ) * D) / N < δ :=
    (div_lt_iff₀ hN').mpr (by
      rw [mul_comm δ]
      exact (div_lt_iff₀ hδ).mp (max_lt_iff.mp hN).2)
  have hB' : 0 < B := zero_lt_one.trans_le hB
  refine ⟨(B + 1) ^ N + 1, by positivity, ?_⟩
  intro X g hs hcurv hi hseg T
  let _ := g.charts
  let _ := T.vertexFinite
  obtain ⟨c, hc⟩ := choose_puncture T
  obtain ⟨f, hf⟩ := exists_punctured_chart g hs c
  have hI : ENNReal.ofReal (3 * δ) < globalInjectivityRadius g.weight :=
    (ENNReal.ofReal_lt_ofReal_iff hε).mpr he |>.trans_le hi
  obtain ⟨hinj, hr⟩ := uniform_edge_ratio T hB hA hsize hseg c hc f hf.1
    (hstep X g c f hf K δ hK hδ hsmall hcurv hI) (by exact_mod_cast hN') hb
  exact ⟨f ∘ vertex T, nearest_radius hinj hr⟩

open _root_.Classical in
/-- The finite GGN estimate on the original one-skeleton, with no
hypothesis about a layout, a circle packing or planar graph resistance. -/
theorem sphere_resistance_count (A L : NNReal) (D K ε : ℝ) (d : ℕ)
    (hA : 0 < A) (hK : 0 ≤ K) (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∀ (X : ProperPointedMeasured) (g : SmoothRealization X),
      Nonempty (X ≃ₜ WP.Topology.StandardOrientable.model 0 0) →
      (letI := g.charts
       ∀ i z, z ∈ (g.atlas.chart i).target → |localCurvature g.weight i z| ≤ K) →
      (letI := g.charts; ENNReal.ofReal ε ≤ globalInjectivityRadius g.weight) →
      (∀ x y : X, ∃ γ : ℝ → X, IsN1MinimizingSegment x y γ) →
      ∀ T : ClosedSurfaceTriangulation X A L D,
      letI := T.vertexFinite
      (∀ x, (triangleOneSkeleton T.vertices).degree x ≤ d) → ∀ u : ℝ, 1 ≤ u →
      ((resistanceFailureVertices (triangleOneSkeleton T.vertices) c u).card : ℝ≥0∞) ≤
        ENNReal.ofReal (c⁻¹ * resistanceFailureRate u) * (Fintype.card T.Vertex : ℝ≥0∞) := by
  obtain ⟨C, hC, hl⟩ := sphere_separated_layout A L D K ε hA hK hε
  obtain ⟨c, hc, hcount⟩ := resistance_count_of_layout d C hC
  refine ⟨c, hc, ?_⟩
  intro X g hs hk hi hseg T
  let _ := T.vertexFinite
  exact hcount T.Vertex _ (hl X g hs hk hi hseg T)

end WP.V5.Spectral.PlanarCutoffs.LocalDistortion
