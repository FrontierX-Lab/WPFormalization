import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedOriginHorizontalDistance
import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedOriginFoldedHorocycleTop
import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedOriginRootRedPeriod

/-! The actual two vertical parts and the horizontal part of Budd–Curien
Proposition 41, for both contour intervals on the same developed quotient. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
open Set
open scoped MatrixGroups UpperHalfPlane
open WP.Geometry.HyperbolicMargulis WP.Geometry.HyperbolicCusps
open WP.Geometry.HyperbolicModel.Axial.AxisClassification

namespace WP.V5.Brownian.BC

open Common WP.V5.Brownian.BC.Geometry
open WP.V5.Local WP.V5.Local.Representation

private theorem finite_origin_period_pos (t : StrictFiniteTree 0) (R : FiniteRealization t.val) :
    0 < finiteOriginPeriod t R := by
  let := R.verticesFinite
  let := Fintype.ofFinite (Vertex (.inl t.val))
  exact inv_pos.mpr (div_pos (Real.sqrt_pos.mpr (by norm_num))
    (OriginLevelDictionary.actual_finiteOriginScale_positive t))

private theorem finite_origin_height_at_label_antitone (t : StrictFiniteTree 0) (R : FiniteRealization t.val) :
    Antitone (fun l : ℝ => Real.exp (-l/2)/finiteOriginPeriod t R) := by
  intro a b hab
  have h : -b/2 ≤ -a/2 := by linarith only [hab]
  exact div_le_div_of_nonneg_right (Real.exp_le_exp.mpr h) (finite_origin_period_pos t R).le

/-- The vertical–horizontal–vertical path in the actual original
quotient has the exact label costs and the logarithmic horizontal cost. -/
theorem finiteOrigin_horocycle_path_le_label_dip
    (F : ClassicalFiniteGeometrySource) (t : StrictFiniteTree 0)
    (p q : ℍ) (a b m : ℝ) (hA : m ≤ a) (hB : m ≤ b) (hW : |q.re-p.re| ≤ 1) :
    let R := F.realize t
    let Δ := R.cusps.lift.group
    letI : DiscreteTopology Δ := R.cusps.discrete
    letI : IsCancelSMul Δ ℍ := R.cusps.free
    let P := finiteOriginUnitFrame t R
    let h (l : ℝ) := Real.exp (-l/2)/finiteOriginPeriod t R
    let π := WP.Geometry.HyperbolicModel.OrbitSurface.projection Δ
    p.im = h a → q.im = h b →
    (∀ x ∈ Ioo (min p.re q.re) (max p.re q.re), originRedHeight Δ P x ≤ h m) →
    dist (π (P • p)) (π (P • q)) ≤ (a+b-2*m)/2+2*Real.log (t.val.1.numLeaves:ℝ)+10 := by
  intro R Δ P h π hp hq hGraph
  let : DiscreteTopology Δ := R.cusps.discrete
  let : IsCancelSMul Δ ℍ := R.cusps.free
  have hP : 0 < finiteOriginPeriod t R := finite_origin_period_pos t R
  have hHeight : 0 < h m := div_pos (Real.exp_pos _) hP
  let p' : ℍ := ⟨⟨p.re,h m⟩,hHeight⟩
  let q' : ℍ := ⟨⟨q.re,h m⟩,hHeight⟩
  have hLog (l : ℝ) : Real.log (h l) = -l/2-Real.log (finiteOriginPeriod t R) := by
    change Real.log (Real.exp (-l/2)/finiteOriginPeriod t R) = _
    rw [Real.log_div (Real.exp_ne_zero _) hP.ne',Real.log_exp]
  have hVertical (z : ℍ) (l : ℝ) (hZ : z.im = h l) (hM : m ≤ l) :
      dist z (⟨⟨z.re,h m⟩,hHeight⟩ : ℍ) = (l-m)/2 := by
    rw [UpperHalfPlane.dist_of_re_eq (show z.re = (⟨⟨z.re,h m⟩,hHeight⟩ : ℍ).re from rfl),
      Real.dist_eq,hZ,show (⟨⟨z.re,h m⟩,hHeight⟩ : ℍ).im = h m from rfl,hLog,hLog,
      abs_of_nonpos (by linarith only [hM])]
    ring
  have hPdist : dist p p' = (a-m)/2 := hVertical p a hp hA
  have hQdist : dist q q' = (b-m)/2 := hVertical q b hq hB
  have hHorizontal := finiteOrigin_horizontal_dist_le_paper_bound_across_cut F t p' q' rfl hW hGraph
  have hDistance : dist (π (P • p)) (π (P • q)) ≤ dist p q :=
    (WP.Geometry.HyperbolicModel.OrbitSurface.dist_projection_le Δ _ _).trans_eq
      ((isometry_smul ℍ P).dist_eq _ _)
  linarith only [hDistance,dist_triangle p p' q,dist_triangle p' q' q,
    dist_comm q' q,hPdist,hQdist,hHorizontal]

private theorem point_in_chain_window (x : ℕ → ℝ) {a b : ℕ} (hAB : a < b)
    {z : ℝ} (hz : z ∈ Icc (x a) (x b)) :
    ∃ i, a ≤ i ∧ i < b ∧ z ∈ Icc (x i) (x (i+1)) := by
  induction b with
  | zero => omega
  | succ b ih =>
      by_cases ha : a = b
      · exact ⟨b,ha.le,Nat.lt_succ_self _,ha ▸ hz⟩
      by_cases h : z ≤ x b
      · obtain ⟨i,hi,hi',hZ⟩ := ih (by omega) ⟨hz.1,h⟩
        exact ⟨i,hi,hi'.trans (Nat.lt_succ_self _),hZ⟩
      · exact ⟨b,by omega,Nat.lt_succ_self _,⟨le_of_not_ge h,hz.2⟩⟩

private theorem actual_red_height_le_of_visit_range
    (t : StrictFiniteTree 0) (R : FiniteRealization t.val) (hN : 2 ≤ t.val.1.numLeaves)
    (x : ℕ → ℝ) (hx : StrictMono x) (D : ℕ)
    (rows : (i : Fin D) → FiniteOriginIndexedRedVisit t R (finiteOppositeVisitAt t.val i.val)
      (x i.val) (x (i.val+1))) {a b : ℕ} (hab : a < b) (hb : b ≤ D) (m : ℝ)
    (hm : ∀ i : Fin D, a ≤ i.val → i.val < b → m ≤ incomingLabel (.inl t.val) (rows i).child)
    (z : ℝ) (hz : z ∈ Icc (x a) (x b)) :
    originRedHeight R.cusps.lift.group (finiteOriginUnitFrame t R) z ≤
      Real.exp (-m/2)/finiteOriginPeriod t R := by
  obtain ⟨i,hi,hi',hZ⟩ := point_in_chain_window x hab hz
  let k : Fin D := ⟨i,hi'.trans_le hb⟩
  have hBound := (rows k).closed_window_red_height_le_label hN (hx (Nat.lt_succ_self i)) z hZ
  exact hBound.trans (finite_origin_height_at_label_antitone t R (hm k hi hi'))

/-- The first physical contour interval gives the label bound of BC
Proposition 41. The second bound uses the complementary interval with the
true period-one identification, and pays the same horizontal cost. -/
theorem finiteOrigin_actual_contour_leaf_label_bounds
    (F : ClassicalFiniteGeometrySource) (t : StrictFiniteTree 0) (hN : 2 ≤ t.val.1.numLeaves)
    (x : ℕ → ℝ) (hx : StrictMono x) (h0 : x 0 = 0) (D : ℕ) (hD : x D = 1)
    (p q : ℍ) {a b : ℕ} (hab : a < b) (hb : b ≤ D)
    (hp : p.re = x a) (hq : q.re = x b) (L₀ L₁ m m' : ℝ)
    (hm₀ : m ≤ L₀) (hm₁ : m ≤ L₁) (hm₀' : m' ≤ L₀) (hm₁' : m' ≤ L₁) :
    let R := F.realize t
    let Δ := R.cusps.lift.group
    letI : DiscreteTopology Δ := R.cusps.discrete
    letI : IsCancelSMul Δ ℍ := R.cusps.free
    let P := finiteOriginUnitFrame t R
    let π := WP.Geometry.HyperbolicModel.OrbitSurface.projection Δ
    let h (l : ℝ) := Real.exp (-l/2)/finiteOriginPeriod t R
    ∀ (rows : (i : Fin D) → FiniteOriginIndexedRedVisit t R (finiteOppositeVisitAt t.val i.val)
      (x i.val) (x (i.val+1))),
      p.im = h L₀ → q.im = h L₁ →
      (∀ i : Fin D, a ≤ i.val → i.val < b → m ≤ incomingLabel (.inl t.val) (rows i).child) →
      (∀ i : Fin D, (b ≤ i.val ∨ i.val < a) → m' ≤ incomingLabel (.inl t.val) (rows i).child) →
      dist (π (P • p)) (π (P • q)) ≤
        min ((L₀+L₁-2*m)/2) ((L₀+L₁-2*m')/2)+2*Real.log (t.val.1.numLeaves:ℝ)+10 := by
  intro R Δ P π h rows hpI hqI hMin hMin'
  let : DiscreteTopology Δ := R.cusps.discrete
  let : IsCancelSMul Δ ℍ := R.cusps.free
  let H := originRedHeight Δ P
  have hA : 0 ≤ x a := by rw [←h0]; exact hx.monotone (Nat.zero_le _)
  have hB : x b ≤ 1 := by rw [←hD]; exact hx.monotone hb
  have hOrder : p.re ≤ q.re := by rw [hp,hq]; exact (hx hab).le
  have hSpan : |q.re-p.re| ≤ 1 := by
    rw [hp,hq,abs_of_nonneg (sub_nonneg.mpr (hx hab).le)]
    linarith only [hA,hB]
  have hLeft := finiteOrigin_horocycle_path_le_label_dip F t p q L₀ L₁ m hm₀ hm₁ hSpan hpI hqI
    (by
      intro z hz
      rw [min_eq_left hOrder,max_eq_right hOrder,hp,hq] at hz
      exact actual_red_height_le_of_visit_range t R hN x hx D rows hab hb m hMin z ⟨hz.1.le,hz.2.le⟩)
  let p' : ℍ := (1:ℝ) +ᵥ p
  have hpRe : p'.re = x a+1 := by rw [show p'.re = (1:ℝ)+p.re from UpperHalfPlane.vadd_re ..,hp,add_comm]
  have hpIm : p'.im = h L₀ := by simpa only [p',UpperHalfPlane.vadd_im] using hpI
  have hOtherOrder : q.re ≤ p'.re := by rw [hq,hpRe]; linarith only [hA,hB]
  have hOtherWidth : |p'.re-q.re| ≤ 1 := by
    rw [abs_of_nonneg (sub_nonneg.mpr hOtherOrder),hpRe,hq]
    linarith only [(hx hab).le]
  obtain ⟨c,hc,hFrame⟩ := finiteOriginUnitFrame_primitive t R
  have hOther := finiteOrigin_horocycle_path_le_label_dip F t q p' L₁ L₀ m' hm₁' hm₀' hOtherWidth hqI hpIm
    (by
      intro z hz
      rw [min_eq_left hOtherOrder,max_eq_right hOtherOrder,hq,hpRe] at hz
      by_cases hOne : z ≤ 1
      · have hb' : b < D := hx.lt_iff_lt.mp (hz.1.trans_le (hD.symm ▸ hOne))
        apply actual_red_height_le_of_visit_range t R hN x hx D rows hb' le_rfl m'
          (fun i hi _ => hMin' i (Or.inl hi)) z
        exact ⟨hz.1.le,hD.symm ▸ hOne⟩
      · have hZ : z-1 ∈ Icc (x 0) (x a) := by
          rw [h0]
          exact ⟨by linarith only [lt_of_not_ge hOne],by linarith only [hz.2]⟩
        have ha' : 0 < a := hx.lt_iff_lt.mp (by rw [h0]; linarith only [lt_of_not_ge hOne,hz.2])
        have hZeq : H z = H (z-1) := by
          simpa only [H,Int.cast_one,sub_add_cancel] using originRedHeight_int_periodic Δ P c hc hFrame (z-1) 1
        change H z ≤ h m'
        rw [hZeq]
        exact actual_red_height_le_of_visit_range t R hN x hx D rows ha' (hab.le.trans hb) m'
          (fun i _ hi => hMin' i (Or.inr hi)) (z-1) hZ)
  have hShift : P • p' = c • (P • p) := by
    have he := signed_unipotent_action (inFrame P (c:SL(2,ℝ))) 1 hFrame p
    change (P⁻¹*(c:SL(2,ℝ))*P) • p = p' at he
    rw [←he]
    change P • ((P⁻¹*(c:SL(2,ℝ))*P) • p) = (c:SL(2,ℝ)) • (P • p)
    simp only [mul_smul,smul_inv_smul]
  have hProj : π (P • p') = π (P • p) := by
    rw [hShift]
    exact WP.Geometry.HyperbolicModel.OrbitSurface.projection_smul Δ c _
  change dist (π (P • q)) (π (P • p')) ≤ _ at hOther
  rw [hProj,dist_comm] at hOther
  rcases le_total ((L₀+L₁-2*m)/2) ((L₀+L₁-2*m')/2) with he | he
  · rw [min_eq_left he]
    exact hLeft
  · rw [min_eq_right he]
    linarith only [hOther]

end WP.V5.Brownian.BC
