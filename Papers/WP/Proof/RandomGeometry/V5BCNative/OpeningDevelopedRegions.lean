import Papers.WP.Proof.RandomGeometry.V5BCNative.VertexRoot.FiniteAddressBridge
import Papers.WP.Proof.Geometry.CuspOpeningBMZRegions
import Papers.WP.Proof.RandomGeometry.V5BCNative.SideDevelopment.Addresses

/-! The common finite developed tree lives inside the unchanged root
half-disk. It follows the normalized hyperbolic side maps of the actual
old atlas, so the non-target fold exteriors are disjoint from the two
target exterior sectors used in (O.3). -/

noncomputable section
set_option autoImplicit false

open Set
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Brownian.BC.OpeningHead

open WP.V5.Local WP.V5.Brownian.BC.Geometry SideDevelopment

/-- The outer open half-plane of a side of the actual standard triangle. -/
def developedSideExterior (j : Fin 3) : Set ℍ :=
  {z | ((sideFrame j)⁻¹ • z).re < 0}

/-- The opposite open half-plane in the same actual side coordinates. -/
def developedSideInterior (j : Fin 3) : Set ℍ :=
  {z | 0 < ((sideFrame j)⁻¹ • z).re}

private theorem old_side_zero_inverse : (sideFrame 0)⁻¹ = sideFrame 1 := by
  have h : (sideFrameSL 0)⁻¹ = sideFrameSL 1 := by
    apply inv_eq_of_mul_eq_one_right
    apply Subtype.ext
    change (!![0,1;-1,1] * !![1,-1;1,0] : Matrix (Fin 2) (Fin 2) ℝ) = 1
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply,Fin.sum_univ_two]
  rw [sideFrame,←QuotientGroup.mk_inv,h]
  rfl

private theorem old_side_one_inverse : (sideFrame 1)⁻¹ = sideFrame 0 := by
  rw [←old_side_zero_inverse,inv_inv]

private theorem old_side_two_identity : sideFrame 2 = 1 := by
  unfold sideFrame sideFrameSL
  simp

private theorem old_side_one_real (z : ℍ) :
    (sideFrame 1 • z).re = (z.re^2+z.im^2-z.re)/(z.re^2+z.im^2) := by
  have h : ((sideFrame 1 • z : ℍ):ℂ) = ((z:ℂ)-1)/(z:ℂ) := by
    rw [sideFrame,WP.V5.Local.Representation.mk_smul,UpperHalfPlane.coe_specialLinearGroup_apply]
    norm_num [sideFrameSL]
    abel
  rw [←UpperHalfPlane.coe_re,h,Complex.div_re,Complex.normSq_apply]
  simp only [Complex.sub_re,Complex.sub_im,Complex.one_re,Complex.one_im,sub_zero,
    UpperHalfPlane.coe_re,UpperHalfPlane.coe_im]
  ring

private theorem old_side_zero_real (z : ℍ) :
    (sideFrame 0 • z).re = (1-z.re)/((1-z.re)^2+z.im^2) := by
  have h : ((sideFrame 0 • z : ℍ):ℂ) = 1/(1-(z:ℂ)) := by
    rw [sideFrame,WP.V5.Local.Representation.mk_smul,UpperHalfPlane.coe_specialLinearGroup_apply]
    norm_num [sideFrameSL]
    abel
  rw [←UpperHalfPlane.coe_re,h,Complex.div_re,Complex.normSq_apply]
  simp only [Complex.one_re,Complex.one_im,Complex.sub_re,Complex.sub_im,zero_sub,
    one_mul,zero_mul,UpperHalfPlane.coe_re,UpperHalfPlane.coe_im]
  ring

/-- The actual root exterior toward the rest of the old tree lies below
the ideal geodesic from 0 to 1, with its Euclidean half-disk equation. -/
theorem old_root_exterior_mem_iff (z : ℍ) :
    z ∈ developedSideExterior 0 ↔ z.re^2+z.im^2 < z.re := by
  change ((sideFrame 0)⁻¹ • z).re < 0 ↔ _
  rw [old_side_zero_inverse,old_side_one_real,div_lt_iff₀ (by positivity),zero_mul,sub_lt_zero]

theorem developed_side_exterior_iff (j : Fin 3) (z : ℍ) :
    z ∈ developedSideExterior j ↔
      if j = 0 then z.re^2+z.im^2 < z.re else if j = 1 then 1 < z.re else z.re < 0 := by
  fin_cases j
  · simpa using old_root_exterior_mem_iff z
  · change ((sideFrame 1)⁻¹ • z).re < 0 ↔ _
    rw [old_side_one_inverse,old_side_zero_real,div_lt_iff₀ (by positivity),zero_mul,sub_lt_zero]
    norm_num
  · change ((sideFrame 2)⁻¹ • z).re < 0 ↔ _
    rw [old_side_two_identity,inv_one,one_smul]
    norm_num

theorem developedInterior_description (j : Fin 3) (z : ℍ) :
    z ∈ developedSideInterior j ↔
      if j = 0 then z.re < z.re^2+z.im^2 else if j = 1 then z.re < 1 else 0 < z.re := by
  fin_cases j
  · change 0 < ((sideFrame 0)⁻¹ • z).re ↔ _
    rw [old_side_zero_inverse,old_side_one_real,lt_div_iff₀ (by positivity),zero_mul,sub_pos]
    norm_num
  · change 0 < ((sideFrame 1)⁻¹ • z).re ↔ _
    rw [old_side_one_inverse,old_side_zero_real,lt_div_iff₀ (by positivity),zero_mul,sub_pos]
    norm_num
  · change 0 < ((sideFrame 2)⁻¹ • z).re ↔ _
    rw [old_side_two_identity,inv_one,one_smul]
    norm_num

private theorem root_exterior_between_vertical_sides {z : ℍ}
    (hz : z.re^2+z.im^2 < z.re) : 0 < z.re ∧ z.re < 1 := by
  refine ⟨(add_nonneg (sq_nonneg _) (sq_nonneg _)).trans_lt hz,?_⟩
  by_contra! hn
  have hp := mul_nonneg (by linarith only [hn] : 0 ≤ z.re) (sub_nonneg.mpr hn)
  nlinarith only [hz,hp,sq_nonneg z.im]

/-- Each exterior lies in the interior half-planes of the other sides. -/
theorem developed_exterior_inside_other_side {j k : Fin 3} (hjk : j ≠ k) :
    developedSideExterior j ⊆ developedSideInterior k := by
  intro z hz
  rw [developed_side_exterior_iff] at hz
  rw [developedInterior_description]
  fin_cases j <;> fin_cases k
  all_goals norm_num at hjk
  all_goals norm_num at hz ⊢
  · exact (root_exterior_between_vertical_sides hz).2
  · exact (root_exterior_between_vertical_sides hz).1
  · have hp := mul_pos (by linarith only [hz] : 0 < z.re) (sub_pos.mpr hz)
    nlinarith only [hp,sq_nonneg z.im]
  · linarith only [hz]
  · nlinarith only [hz,sq_nonneg z.re,sq_nonneg z.im]
  · linarith only [hz]

private theorem old_reversal_positive_iff (c : ℝ) (z : ℍ) :
    0 < (reversal c • z).re ↔ z.re < 0 := by
  have h : ((reversal c • z : ℍ):ℂ) =
      -((Real.exp (-c/2):ℝ):ℂ)/(((Real.exp (c/2):ℝ):ℂ)*(z:ℂ)) := by
    rw [reversal,WP.V5.Local.Representation.mk_smul,UpperHalfPlane.coe_specialLinearGroup_apply]
    simp [reversalSL]
  rw [←UpperHalfPlane.coe_re,h,Complex.div_re]
  have hDen : 0 < Complex.normSq (((Real.exp (c/2):ℝ):ℂ)*(z:ℂ)) := by
    apply Complex.normSq_pos.mpr
    exact mul_ne_zero (by exact_mod_cast (Real.exp_pos (c/2)).ne') z.ne_zero
  rw [←add_div,lt_div_iff₀ hDen,zero_mul]
  simp only [Complex.neg_re,Complex.neg_im,Complex.ofReal_re,Complex.ofReal_im,neg_zero,
    Complex.mul_re,zero_mul,sub_zero,add_zero,UpperHalfPlane.coe_re]
  rw [neg_mul,neg_pos,←mul_assoc]
  have hp : 0 < Real.exp (-c/2)*Real.exp (c/2) := by positivity
  simpa only [mul_zero] using (mul_lt_mul_iff_right₀ hp :
    (Real.exp (-c/2)*Real.exp (c/2))*z.re < (Real.exp (-c/2)*Real.exp (c/2))*0 ↔ z.re < 0)

/-- The true developed transition crosses the corresponding complete
geodesic. The interior side of the child is on the exterior of the parent. -/
theorem developed_step_crosses_side (j k : Fin 3) (c : ℝ) (z : ℍ) :
    developingStep j k c • z ∈ developedSideExterior j ↔
      z ∈ developedSideInterior k := by
  let w := (sideFrame j)⁻¹ • (developingStep j k c • z)
  have h : reversal c • w = (sideFrame k)⁻¹ • z := by
    dsimp only [w]
    rw [←mul_smul,←mul_smul]
    congr 1
    unfold developingStep seamMap
    group
  change w.re < 0 ↔ 0 < ((sideFrame k)⁻¹ • z).re
  rw [←h]
  exact (old_reversal_positive_iff c w).symm

/-- The same transition sends the exterior of the other piece into the
inward half-plane of the current piece. -/
theorem developed_step_crosses_exterior (j k : Fin 3) (c : ℝ) (z : ℍ) :
    developingStep j k c • z ∈ developedSideInterior j ↔
      z ∈ developedSideExterior k := by
  let w := (sideFrame j)⁻¹ • (developingStep j k c • z)
  have h : reversal c • w = (sideFrame k)⁻¹ • z := by
    dsimp only [w]
    rw [←mul_smul,←mul_smul]
    congr 1
    unfold developingStep seamMap
    group
  have hRev : reversal c * reversal c = 1 := by
    apply psl_eq_of_agree_two _ _ (sidePoint 2 0) (sidePoint 2 1)
      (fun he => zero_ne_one (sidePoint_injective 2 he))
    all_goals rw [mul_smul,reversal_smul,reversal_smul,one_smul]
    all_goals congr 1 <;> ring
  have hr := old_reversal_positive_iff c (reversal c • w)
  rw [←mul_smul,hRev,one_smul,h] at hr
  exact hr

/-- Every path from the root into the common developed tree stays in its
actual root exterior, all the way to the strict inward side of its
incoming edge. -/
theorem actual_developed_inner_tree_in_root_half_disk {c : Code} (D : DevelopingAtlas c)
    (p : List Bool) (hp : ValidAddress c p) {z : ℍ} (hz : z ∈ developedSideInterior 0) :
    D.chart (addressVertex c p hp) • z ∈ developedSideExterior 0 := by
  induction p using List.reverseRecOn generalizing z with
  | nil =>
    have hJoin : AdjacentSides c (rootVertex c) 0 (addressVertex c [] hp) 0 :=
      ⟨rfl,[],rfl,Or.inl ⟨rfl,rfl,rfl⟩⟩
    rw [chart_step D _ _ _ _ hJoin,D.root_chart,one_mul]
    exact (developed_step_crosses_side 0 0 _ z).mpr hz
  | append_singleton p b ih =>
    have hPre := validAddress_of_snoc hp
    have hJoin : AdjacentSides c (addressVertex c p hPre) (childSide b)
        (addressVertex c (p++[b]) hp) 0 :=
      ⟨rfl,p++[b],rfl,Or.inr ⟨p,b,rfl,rfl,rfl⟩⟩
    rw [chart_step D _ _ _ _ hJoin,mul_smul]
    apply ih hPre
    apply developed_exterior_inside_other_side (show childSide b ≠ 0 by cases b <;> decide)
    exact (developed_step_crosses_side (childSide b) 0 _ z).mpr hz

/-- Any exterior of a non-target fold lies in the original root half-disk.
Neither the positive replacement circle on the left nor the target
vertical side on the right touches these old exteriors. -/
theorem actual_developed_nonroot_fold_between_target_sides {c : Code} (D : DevelopingAtlas c)
    (p : List Bool) (hp : ValidAddress c p) {j : Fin 3} (hj : j ≠ 0)
    {z : ℍ} (hz : z ∈ developedSideExterior j) :
    let w := D.chart (addressVertex c p hp) • z
    w.re^2+w.im^2 < w.re ∧ 0 < w.re ∧ w.re < 1 := by
  let w := D.chart (addressVertex c p hp) • z
  have h := (old_root_exterior_mem_iff w).mp
    (actual_developed_inner_tree_in_root_half_disk D p hp (developed_exterior_inside_other_side hj hz))
  exact ⟨h,root_exterior_between_vertical_sides h⟩

open WP.V5.CuspOpening WP.V5.Brownian.BC.Common

/-- The actual new target pairing and its inverse send every other old
fold exterior to the corresponding outer half-plane. This checks the
noninterference of the two target sides in a positive opening. -/
theorem opened_target_pairing_separates_other_fold_exteriors {c : Code} (D : DevelopingAtlas c)
    (p : List Bool) (hp : ValidAddress c p) {j : Fin 3} (hj : j ≠ 0)
    {z : ℍ} (hz : z ∈ developedSideExterior j) {d : ℝ} (hd : 0 ≤ d) :
    let w := D.chart (addressVertex c p hp) • z
    let u := (openingMatrix d)⁻¹ • w
    1 < (openingMatrix d • w).re ∧ d*(u.re^2+u.im^2)+u.re < 0 := by
  intro w u
  obtain ⟨_,hL,hR⟩ := actual_developed_nonroot_fold_between_target_sides D p hp hj hz
  refine ⟨(opening_matrix_strict_right_side d w).mpr ?_,
    (opening_matrix_strict_left_side d u).mp ?_⟩
  · exact add_pos_of_nonneg_of_pos (mul_nonneg hd (by positivity)) hL
  · change (openingMatrix d • ((openingMatrix d)⁻¹ • w)).re < 1
    rw [smul_inv_smul]
    exact hR

theorem validAddress_of_append {c : Code} (p q : List Bool)
    (h : ValidAddress c (p++q)) : ValidAddress c p := by
  induction q using List.reverseRecOn with
  | nil => simpa only [List.append_nil] using h
  | append_singleton q e ih =>
    rw [←List.append_assoc] at h
    exact ih (validAddress_of_snoc h)

theorem developed_child_prefix_exterior {c : Code} (D : DevelopingAtlas c)
    (p : List Bool) (hp : ValidAddress c p) (b : Bool) (q : List Bool)
    (h : ValidAddress c (p++b::q)) {z : ℍ} (hz : z ∈ developedSideInterior 0) :
    (D.chart (addressVertex c p hp))⁻¹ •
      (D.chart (addressVertex c (p++b::q) h) • z) ∈ developedSideExterior (childSide b) := by
  induction q using List.reverseRecOn generalizing z with
  | nil =>
    have hJoin : AdjacentSides c (addressVertex c p hp) (childSide b)
        (addressVertex c (p++[b]) h) 0 :=
      ⟨rfl,p++[b],rfl,Or.inr ⟨p,b,rfl,rfl,rfl⟩⟩
    rw [chart_step D _ _ _ _ hJoin,mul_smul,inv_smul_smul]
    exact (developed_step_crosses_side (childSide b) 0 _ z).mpr hz
  | append_singleton q e ih =>
    have hPath : p++b::(q++[e]) = (p++b::q)++[e] := by
      simp only [List.append_assoc,List.cons_append]
    have hAll : ValidAddress c ((p++b::q)++[e]) := hPath ▸ h
    have hPre := validAddress_of_snoc hAll
    have hChart : addressVertex c (p++b::(q++[e])) h =
        addressVertex c ((p++b::q)++[e]) hAll := Subtype.ext (congrArg some hPath)
    have hJoin : AdjacentSides c (addressVertex c (p++b::q) hPre) (childSide e)
        (addressVertex c ((p++b::q)++[e]) hAll) 0 :=
      ⟨rfl,(p++b::q)++[e],rfl,Or.inr ⟨p++b::q,e,rfl,rfl,rfl⟩⟩
    rw [hChart,chart_step D _ _ _ _ hJoin,mul_smul]
    apply ih hPre
    apply developed_exterior_inside_other_side (show childSide e ≠ 0 by cases e <;> decide)
    exact (developed_step_crosses_side (childSide e) 0 _ z).mpr hz

/-- A real terminal address has no strict extension in either kind of code. -/
theorem no_extension_of_terminal {c : Code} {p : List Bool}
    (hp : ValidAddress c p) (hl : IsLeaf c (addressVertex c p hp))
    (q : List Bool) (hq : q ≠ []) : ¬ValidAddress c (p++q) := by
  cases q with
  | nil => exact (hq rfl).elim
  | cons b r =>
    intro h
    have he : p++b::r = (p++[b])++r := by simp [List.append_assoc]
    rw [he] at h
    have hChild := validAddress_of_append (p++[b]) r h
    cases ht : trace c p with
    | none => simp [ValidAddress,ht] at hp
    | some u =>
      obtain ⟨state,l⟩ := u
      cases state with
      | finite a =>
        cases a with
        | nil => simp [ValidAddress,FirstCut.trace_append_one,ht,nextState] at hChild
        | node ab l r => simp [IsLeaf,vertexAngles,addressVertex,ht,nodeAngles] at hl
      | spine k =>
        cases c with
        | inl t => simp [ValidAddress,FirstCut.trace_append_one,ht,nextState] at hChild
        | inr w => simp [IsLeaf,vertexAngles,addressVertex,ht,nodeAngles] at hl

theorem branch_of_nonprefix_paths (p q : List Bool)
    (hp : ∀ r, p++r ≠ q) (hq : ∀ r, q++r ≠ p) :
    ∃ v b e s t, b ≠ e ∧ p = v++b::s ∧ q = v++e::t := by
  induction p generalizing q with
  | nil => exact (hp q (List.nil_append q)).elim
  | cons b s ih =>
    cases q with
    | nil => exact (hq (b::s) (List.nil_append _)).elim
    | cons e t =>
      by_cases he : b = e
      · subst e
        obtain ⟨v,f,g,r,l,hfg,hs,ht⟩ := ih t
          (fun x hx => hp x (congrArg (b::·) hx)) (fun x hx => hq x (congrArg (b::·) hx))
        exact ⟨b::v,f,g,r,l,hfg,congrArg (b::·) hs,congrArg (b::·) ht⟩
      · exact ⟨[],b,e,s,t,he,rfl,rfl⟩

/-- The terminal regions of two distinct actual addresses are separated by
the two child sides at their first split. Each region is the inward half-plane
of that leaf's incoming side. -/
theorem actual_developed_terminal_address_regions_disjoint {c : Code}
    (D : DevelopingAtlas c) (p q : List Bool) (hp : ValidAddress c p)
    (hq : ValidAddress c q) (hpL : IsLeaf c (addressVertex c p hp))
    (hqL : IsLeaf c (addressVertex c q hq)) (hpq : p ≠ q) :
    Disjoint ((fun z : ℍ => D.chart (addressVertex c p hp) • z) '' developedSideInterior 0)
      ((fun z : ℍ => D.chart (addressVertex c q hq) • z) '' developedSideInterior 0) := by
  have hP (r : List Bool) : p++r ≠ q := by
    intro h
    have hr : r ≠ [] := by
      rintro rfl
      exact hpq (by simpa using h)
    exact no_extension_of_terminal hp hpL r hr (h.symm ▸ hq)
  have hQ (r : List Bool) : q++r ≠ p := by
    intro h
    have hr : r ≠ [] := by
      rintro rfl
      exact hpq.symm (by simpa using h)
    exact no_extension_of_terminal hq hqL r hr (h.symm ▸ hp)
  obtain ⟨v,b,e,s,r,hbe,rfl,rfl⟩ := branch_of_nonprefix_paths p q hP hQ
  let hv := validAddress_of_append v (b::s) hp
  apply disjoint_left.mpr
  rintro x ⟨z,hz,hzx⟩ ⟨u,hu,hux⟩
  let w := (D.chart (addressVertex c v hv))⁻¹ • x
  have hWest : w ∈ developedSideExterior (childSide b) := by
    rw [show w = (D.chart (addressVertex c v hv))⁻¹ •
      (D.chart (addressVertex c (v++b::s) hp) • z) from congrArg _ hzx.symm]
    exact developed_child_prefix_exterior D v hv b s hp hz
  have hEast : w ∈ developedSideExterior (childSide e) := by
    rw [show w = (D.chart (addressVertex c v hv))⁻¹ •
      (D.chart (addressVertex c (v++e::r) hq) • u) from congrArg _ hux.symm]
    exact developed_child_prefix_exterior D v hv e r hq hu
  have hSides : childSide b ≠ childSide e := by
    cases b <;> cases e <;> simp_all [childSide]
  have hInterior := developed_exterior_inside_other_side hSides hWest
  change 0 < ((sideFrame (childSide e))⁻¹ • w).re at hInterior
  change ((sideFrame (childSide e))⁻¹ • w).re < 0 at hEast
  exact not_lt_of_ge hInterior.le hEast

/-- The original finite developed outer half-planes on two distinct
non-target leaf vertices are disjoint. -/
theorem actual_developed_distinct_fold_exteriors_disjoint (t : FiniteTree)
    (D : DevelopingAtlas (.inl t)) (p q : List Bool) (hp : ValidAddress (.inl t) p)
    (hq : ValidAddress (.inl t) q) (hpL : IsLeaf (.inl t) (addressVertex (.inl t) p hp))
    (hqL : IsLeaf (.inl t) (addressVertex (.inl t) q hq)) (hpq : p ≠ q)
    {i j : Fin 3} (hi : i ≠ 0) (hj : j ≠ 0) :
    Disjoint ((fun z : ℍ => D.chart (addressVertex (.inl t) p hp) • z) ''
      developedSideExterior i) ((fun z : ℍ => D.chart (addressVertex (.inl t) q hq) • z) ''
      developedSideExterior j) :=
  (actual_developed_terminal_address_regions_disjoint D p q hp hq hpL hqL hpq).mono
    (Set.image_mono (fun _ hz => developed_exterior_inside_other_side hi hz))
    (Set.image_mono (fun _ hz => developed_exterior_inside_other_side hj hz))


/-- Interior of the actual triangle in the fixed three side frames. -/
def developedTriangleInterior : Set ℍ := {z | ∀ j : Fin 3, z ∈ developedSideInterior j}

theorem isOpen_developedTriangleInterior : IsOpen developedTriangleInterior := by
  have h : developedTriangleInterior = ⋂ j : Fin 3, developedSideInterior j := by
    ext z
    simp [developedTriangleInterior]
  rw [h]
  exact isOpen_iInter_of_finite (fun j => isOpen_lt continuous_const (by fun_prop))

theorem developedTriangleInterior_nonempty : developedTriangleInterior.Nonempty := by
  let z : ℍ := ⟨⟨(1/2:ℝ),1⟩,by norm_num⟩
  refine ⟨z,fun j => (developedInterior_description j z).mpr ?_⟩
  fin_cases j <;> norm_num [z]

private theorem inward_exterior_contradiction {j : Fin 3} {z : ℍ}
    (hi : z ∈ developedSideInterior j) (he : z ∈ developedSideExterior j) : False := by
  change 0 < ((sideFrame j)⁻¹ • z).re at hi
  change ((sideFrame j)⁻¹ • z).re < 0 at he
  exact (not_lt_of_ge hi.le) he

/-- The complete inward half-planes of two distinct true leaves are disjoint,
including the original implicit incoming leaf if it is one of the two. -/
theorem actual_developed_terminal_regions_disjoint {c : Code} (D : DevelopingAtlas c)
    {v w : Vertex c} (hv : IsLeaf c v) (hw : IsLeaf c w) (hne : v ≠ w) :
    Disjoint ((fun z : ℍ => D.chart v • z) '' developedSideInterior 0)
      ((fun z : ℍ => D.chart w • z) '' developedSideInterior 0) := by
  rcases v with ⟨p,hp⟩
  rcases w with ⟨q,hq⟩
  cases p with
  | none =>
    cases q with
    | none => exact (hne rfl).elim
    | some q =>
      apply disjoint_left.mpr
      rintro z ⟨a,ha,rfl⟩ ⟨b,hb,hbEq⟩
      change D.chart (addressVertex c q hq) • b = D.chart (rootVertex c) • a at hbEq
      rw [D.root_chart,one_smul] at hbEq
      exact inward_exterior_contradiction ha
        (hbEq ▸ actual_developed_inner_tree_in_root_half_disk D q hq hb)
  | some p =>
    cases q with
    | none =>
      apply disjoint_right.mpr
      rintro z ⟨b,hb,rfl⟩ ⟨a,ha,haEq⟩
      change D.chart (addressVertex c p hp) • a = D.chart (rootVertex c) • b at haEq
      rw [D.root_chart,one_smul] at haEq
      exact inward_exterior_contradiction hb
        (haEq ▸ actual_developed_inner_tree_in_root_half_disk D p hp ha)
    | some q =>
      have hpq : p ≠ q := fun he => hne (Subtype.ext (congrArg some he))
      exact actual_developed_terminal_address_regions_disjoint D p q hp hq hv hw hpq

/-- The terminal region of a true leaf avoids the developed interior of
every different actual triangle. -/
theorem actual_developed_terminal_region_avoids_tile {c : Code} (D : DevelopingAtlas c)
    {v w : Vertex c} (hv : IsLeaf c v) (hne : v ≠ w) :
    Disjoint ((fun z : ℍ => D.chart v • z) '' developedSideInterior 0)
      ((fun z : ℍ => D.chart w • z) '' developedTriangleInterior) := by
  classical
  rcases v with ⟨p,hp⟩
  rcases w with ⟨q,hq⟩
  cases p with
  | none =>
    cases q with
    | none => exact (hne rfl).elim
    | some q =>
      apply disjoint_left.mpr
      rintro z ⟨a,ha,rfl⟩ ⟨b,hb,hbEq⟩
      change D.chart (addressVertex c q hq) • b = D.chart (rootVertex c) • a at hbEq
      rw [D.root_chart,one_smul] at hbEq
      exact inward_exterior_contradiction ha
        (hbEq ▸ actual_developed_inner_tree_in_root_half_disk D q hq (hb 0))
  | some p =>
    cases q with
    | none =>
      apply disjoint_right.mpr
      rintro z ⟨b,hb,rfl⟩ ⟨a,ha,haEq⟩
      change D.chart (addressVertex c p hp) • a = D.chart (rootVertex c) • b at haEq
      rw [D.root_chart,one_smul] at haEq
      exact inward_exterior_contradiction (hb 0)
        (haEq ▸ actual_developed_inner_tree_in_root_half_disk D p hp ha)
    | some q =>
      have hpq : p ≠ q := fun he => hne (Subtype.ext (congrArg some he))
      have hP (r : List Bool) : p++r ≠ q := by
        intro h
        have hr : r ≠ [] := by
          rintro rfl
          exact hpq (by simpa using h)
        exact no_extension_of_terminal hp hv r hr (h.symm ▸ hq)
      by_cases hPre : ∃ r, q++r = p
      · obtain ⟨r,he⟩ := hPre
        cases r with
        | nil => exact (hpq (by simpa using he.symm)).elim
        | cons b r =>
          subst p
          apply disjoint_left.mpr
          rintro z ⟨a,ha,haEq⟩ ⟨b',hb,rfl⟩
          have hWest := developed_child_prefix_exterior D q hq b r hp ha
          change D.chart (addressVertex c (q++b::r) hp) • a =
            D.chart (addressVertex c q hq) • b' at haEq
          rw [haEq,inv_smul_smul] at hWest
          exact inward_exterior_contradiction (hb (childSide b)) hWest
      · have hQ (r : List Bool) : q++r ≠ p := fun h => hPre ⟨r,h⟩
        obtain ⟨v,b,e,s,r,hbe,rfl,rfl⟩ := branch_of_nonprefix_paths p q hP hQ
        let h := validAddress_of_append v (b::s) hp
        apply disjoint_left.mpr
        rintro z ⟨a,ha,haEq⟩ ⟨b',hb,hbEq⟩
        have hWest := developed_child_prefix_exterior D v h b s hp ha
        have hEast := developed_child_prefix_exterior D v h e r hq (hb 0)
        change D.chart (addressVertex c (v++b::s) hp) • a = z at haEq
        change D.chart (addressVertex c (v++e::r) hq) • b' = z at hbEq
        rw [haEq] at hWest
        rw [hbEq] at hEast
        have hSides : childSide b ≠ childSide e := by cases b <;> cases e <;> simp_all [childSide]
        exact inward_exterior_contradiction (developed_exterior_inside_other_side hSides hWest) hEast

end WP.V5.Brownian.BC.OpeningHead
