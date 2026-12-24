import Papers.WP.Proof.RandomGeometry.V5CuspOpening.OpeningOriginGauge
import Papers.WP.Proof.RandomGeometry.V5CuspOpening.OpeningWallRecovery
import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualFiniteWPShapeOriginalTerminalRelation
import Papers.WP.Proof.Local.BorderedWP.TraceCoordinates.PeripheralLengths

/-! Two independently labelled peripheral conjugacies suffice to
recover a common normalized root frame in the actual positive group. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open scoped MatrixGroups UpperHalfPlane
open WP.V5.Local WP.V5.Local.Representation
open WP.V5.RootedHolonomy.PositiveFrame (project)
open WP.V5.Local.BorderedWP.TraceCoordinates (projective_class_neg_eq)
open WP.Geometry.HyperbolicModel.Axial WP.Geometry.HyperbolicModel.Axial.AxisClassification
open WP.V5.Brownian.BC.Geometry WP.V5.CuspOpening

namespace WP.V5.Brownian.BC.OpeningHead

open Common FiniteForestGeometry

local notation "L" => actualFiniteWPLowerUnipotent
local notation "T" => openingMatrix

private theorem alignment_positive_project (A B : SL(2, ℝ))
    (ha : 0 < Matrix.trace A.val) (hb : 0 < Matrix.trace B.val)
    (he : project A = project B) : A = B := by
  rcases sl2_eq_or_eq_neg_of_projective_eq A B he with h | h
  · exact h.symm
  · rw [h,Matrix.SpecialLinearGroup.coe_neg,Matrix.trace_neg] at hb
    linarith

private theorem alignment_commutes {d : ℝ} (hd : 0 < d) (A : SL(2, ℝ))
    (hc : Commute (project A) (project (T d))) : Commute A (T d) := by
  have hp : 0 < Matrix.trace (T d).val := by
    change 0 < Matrix.trace !![1+d,1;d,1]
    rw [Matrix.trace_fin_two]
    simp
    linarith
  have he : A * T d * A⁻¹ = T d := by
    apply alignment_positive_project _ _ (by rwa [trace_conjugate]) hp
    rw [map_mul,map_mul,map_inv,hc.eq,mul_inv_cancel_right]
  exact (mul_inv_eq_iff_eq_mul.mp he)

private theorem alignment_trace (A : SL(2, ℝ)) (u d : ℝ) :
    Matrix.trace (A * L u * A⁻¹ * T d).val =
      (2+d) + u*(A 1 1^2 + d*(A 0 1*(A 1 1-A 0 1))) := by
  have hdet := A.det_coe
  rw [Matrix.det_fin_two] at hdet
  simp only [actualFiniteWPLowerUnipotent,openingMatrix,Matrix.trace_fin_two,
    Matrix.SpecialLinearGroup.coe_mul,Matrix.SpecialLinearGroup.coe_inv,
    Matrix.adjugate_fin_two,Matrix.mul_apply,Fin.sum_univ_two,Matrix.of_apply,
    Matrix.cons_val_zero,Matrix.cons_val_one]
  linear_combination (2+d)*hdet

private theorem alignment_width {d t u : ℝ} (hd : 0 < d) (U A : SL(2, ℝ))
    (hc : Commute (project U) (project (T d)))
    (he : project U * project (L t) * (project U)⁻¹ =
      project A * project (L u) * (project A)⁻¹) :
    t = u*(A 1 1^2 + d*(A 0 1*(A 1 1-A 0 1))) := by
  have hp (X : SL(2, ℝ)) (b : ℝ) : 0 < Matrix.trace (X * L b * X⁻¹).val := by
    rw [trace_conjugate]
    norm_num [actualFiniteWPLowerUnipotent,Matrix.trace_fin_two]
  have h : U * L t * U⁻¹ = A * L u * A⁻¹ := by
    apply alignment_positive_project _ _ (hp _ _) (hp _ _)
    simpa only [map_mul,map_inv] using he
  have hw := alignment_trace A u d
  rw [←h,mul_assoc _ _ (T d),(alignment_commutes hd U hc).inv_left.eq,←mul_assoc,
    mul_assoc U (L t) (T d),trace_conjugate] at hw
  have hk : Matrix.trace (L t * T d).val = 2+d+t := by
    simp [actualFiniteWPLowerUnipotent,openingMatrix,Matrix.trace_fin_two,
      Matrix.SpecialLinearGroup.coe_mul]
    ring
  rw [hk] at hw
  exact add_left_cancel hw

private theorem alignment_zero (A : SL(2, ℝ)) (r : ℝ) (ha : A 0 1 = 0) :
    A * L r * A⁻¹ = L (r * A 1 1^2) := by
  have hdet := A.det_coe
  rw [Matrix.det_fin_two,ha,zero_mul,sub_zero] at hdet
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [actualFiniteWPLowerUnipotent,Matrix.SpecialLinearGroup.coe_mul,
      Matrix.SpecialLinearGroup.coe_inv,Matrix.adjugate_fin_two,Matrix.mul_apply,
      Fin.sum_univ_two,ha]
  all_goals first | exact hdet | simpa only [mul_comm] using hdet | ring

private theorem alignment_identity {d t : ℝ} (hd : 0 < d) (ht : 0 < t) (g : PSL2)
    (hc : Commute g (project (T d))) (he : g * project (L t) * g⁻¹ = project (L t)) :
    g = 1 := by
  obtain ⟨A,rfl⟩ := QuotientGroup.mk_surjective g
  have hp : 0 < Matrix.trace (L t).val := by
    norm_num [actualFiniteWPLowerUnipotent,Matrix.trace_fin_two]
  have hK := (alignment_commutes hd A hc).eq
  have h : A * L t = L t * A := by
    apply mul_inv_eq_iff_eq_mul.mp
    apply alignment_positive_project _ _ (by rwa [trace_conjugate]) hp
    rw [map_mul,map_mul,map_inv]
    exact he
  have hab : A 0 1 = 0 := by
    have h0 := congrArg (fun M : SL(2, ℝ) => M 0 0) h
    by_contra hn
    simp [actualFiniteWPLowerUnipotent,Matrix.SpecialLinearGroup.coe_mul,Matrix.mul_apply,
      Fin.sum_univ_two,hn,ht.ne'] at h0
  have hac : A 1 0 = 0 := by
    have h1 := congrArg (fun M : SL(2, ℝ) => M 0 0) hK
    simp [openingMatrix,Matrix.SpecialLinearGroup.coe_mul,Matrix.mul_apply,Fin.sum_univ_two,
      hab] at h1
    linarith
  have h2 : A 0 0 = A 1 1 := by
    have h1 := congrArg (fun M : SL(2, ℝ) => M 0 1) hK
    simpa [openingMatrix,Matrix.SpecialLinearGroup.coe_mul,Matrix.mul_apply,Fin.sum_univ_two,
      hab] using h1
  have hdet := A.det_coe
  rw [Matrix.det_fin_two,hab,zero_mul,sub_zero,h2] at hdet
  have hs : (A 1 1)^2 = (1:ℝ)^2 := by simpa only [pow_two,one_mul] using hdet
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hs with hA | hA
  · have hx : A = 1 := by
      apply Subtype.ext
      ext i j
      fin_cases i <;> fin_cases j <;> simp [h2,hab,hac,hA]
    rw [hx,QuotientGroup.mk_one]
  · have hx : A = -1 := by
      apply Subtype.ext
      ext i j
      fin_cases i <;> fin_cases j <;> simp [h2,hab,hac,hA]
    rw [hx,projective_class_neg_eq,QuotientGroup.mk_one]

private theorem alignment_at_zero {d t u : ℝ} (hd : 0 < d) (ht : 0 < t) (g : PSL2)
    (A : SL(2, ℝ)) (hc : Commute g (project (T d)))
    (he : g * project (L t) * g⁻¹ = project A * project (L u) * (project A)⁻¹)
    (ha : A 0 1 = 0) (hw : t = u * (A 1 1) ^ 2) : g = 1 := by
  apply alignment_identity hd ht _ hc
  rw [he,←map_inv,←map_mul,←map_mul,alignment_zero _ _ ha,←hw]

private theorem alignment_between {d t u : ℝ} (hd : 0 < d) (ht : 0 < t) (hu : 0 < u)
    (g : PSL2) (A : SL(2, ℝ)) (hc : Commute g (project (T d)))
    (he : g * project (L t) * g⁻¹ = project A * project (L u) * (project A)⁻¹)
    (hl : 1 ≤ (A 1 1) ^ 2) (hp : 0 ≤ A 0 1 * (A 1 1 - A 0 1)) :
    u ≤ t ∧ (t ≤ u → g = 1 ∨ g = project (T d)) := by
  have hw : t = u*(A 1 1^2 + d*(A 0 1*(A 1 1-A 0 1))) := by
    obtain ⟨U,rfl⟩ := QuotientGroup.mk_surjective g
    exact alignment_width hd U A hc he
  have hk : u ≤ u*(A 1 1)^2 := le_mul_of_one_le_right hu.le hl
  rw [mul_add] at hw
  have hh := mul_nonneg hu.le (mul_nonneg hd.le hp)
  refine ⟨by linarith only [hw,hk,hh],?_⟩
  intro htu
  have hz : A 0 1*(A 1 1-A 0 1) = 0 := by
    by_contra hn
    have hpos := mul_pos hu (mul_pos hd (lt_of_le_of_ne hp (Ne.symm hn)))
    linarith only [hw,htu,hk,hpos]
  rw [hz,mul_zero,mul_zero,add_zero] at hw
  rcases mul_eq_zero.mp hz with hz | hz
  · exact Or.inl (alignment_at_zero hd ht g A hc he hz hw)
  · right
    have heq := sub_eq_zero.mp hz
    symm
    apply inv_mul_eq_one.mp
    refine alignment_at_zero (u:=u) hd ht _ ((T d)⁻¹*A)
      ((Commute.refl _).inv_left.mul_left hc) ?_ ?_ ?_
    · rw [map_mul,map_inv]
      simp only [mul_inv_rev,inv_inv]
      calc
        _ = (project (T d))⁻¹ * (g * project (L t) * g⁻¹) * project (T d) := by group
        _ = _ := by rw [he]; group
    · simp [openingMatrix,Matrix.SpecialLinearGroup.coe_mul,Matrix.SpecialLinearGroup.coe_inv,
        Matrix.adjugate_fin_two,Matrix.mul_apply,Fin.sum_univ_two,heq]
    · have ha : ((T d)⁻¹*A) 1 1 = A 1 1 := by
        simp [openingMatrix,Matrix.SpecialLinearGroup.coe_mul,Matrix.SpecialLinearGroup.coe_inv,
          Matrix.adjugate_fin_two,Matrix.mul_apply,Fin.sum_univ_two,heq]
        ring
      rw [ha,hw]

private theorem alignment_bound {d t u : ℝ} (hd : 0 < d) (ht : 0 < t) (hu : 0 < u)
    (G : Subgroup PSL2) (hG : project (T d) ∈ G) (g b : PSL2)
    (hc : Commute g (project (T d)))
    (he : g * project (L t) * g⁻¹ = b * project (L u) * b⁻¹)
    (hStrip : ∃ (c : PSL2) (A : SL(2, ℝ)), c ∈ G ∧
      Commute c (project (T d)) ∧ b = c * project A ∧
      1 ≤ (A 1 1) ^ 2 ∧ 0 ≤ A 0 1 * (A 1 1 - A 0 1)) :
    u ≤ t ∧ (t ≤ u → g ∈ G) := by
  obtain ⟨c,A,hm,ha,rfl,hlo,hp⟩ := hStrip
  have h : c⁻¹ * g * project (L t) * (c⁻¹ * g)⁻¹ =
      project A * project (L u) * (project A)⁻¹ := by
    calc
      _ = c⁻¹ * (g * project (L t) * g⁻¹) * c := by group
      _ = _ := by rw [he]; group
  obtain ⟨h₁,h₂⟩ := alignment_between hd ht hu _ _ (ha.inv_left.mul_left hc) h hlo hp
  refine ⟨h₁,?_⟩
  intro htu
  rcases h₂ htu with h₃ | h₃
  · rwa [←inv_mul_eq_one.mp h₃]
  · rw [inv_mul_eq_iff_eq_mul.mp h₃]
    exact G.mul_mem hm hG

private theorem alignment_root_mem {x : FiniteTree} (D : DevelopingAtlas (.inl x))
    (d : ℝ) : project (T d) ∈ (openingFoldHom D d).range := by
  let v : OpeningFoldIndex x := ⟨rootVertex _,rfl⟩
  refine ⟨FreeGroup.of v,?_⟩
  rw [openingFoldHom,FreeGroup.lift_apply_of,openingFoldGenerator,ite_eq_left (show
    v.val = rootVertex _ from rfl)]
  rfl

private theorem alignment_inner_orbit {G H : Subgroup PSL2} {a b : PSL2}
    (hG : G.map (MulAut.conj a).toMonoidHom = H) (hb : b ∈ H) (g : PSL2) :
    g ∈ G ↔ (b⁻¹ * a) * g * (b⁻¹ * a)⁻¹ ∈ H := by
  have hh : g ∈ G ↔ a * g * a⁻¹ ∈ H := by
    rw [←hG]
    constructor
    · exact fun h => ⟨g,h,rfl⟩
    · rintro ⟨x,hx,h⟩
      have he : x = g := (MulAut.conj a).injective h
      exact he ▸ hx
  rw [hh]
  constructor
  · intro hg
    have h := H.mul_mem (H.mul_mem (H.inv_mem hb) hg) hb
    convert h using 1
    group
  · intro hg
    have h := H.mul_mem (H.mul_mem hb hg) (H.inv_mem hb)
    convert h using 1
    group

private def AlignmentStrip (d : ℝ) (G : Subgroup PSL2) : Prop :=
  ∀ b ∈ G, ∃ (c : PSL2) (A : SL(2, ℝ)), c ∈ G ∧
    Commute c (project (T d)) ∧ b = c * project A ∧
    1 ≤ (A 1 1) ^ 2 ∧ 0 ≤ A 0 1 * (A 1 1 - A 0 1)

private theorem opening_alignment {d t u : ℝ} (hd : 0 < d) (ht : 0 < t) (hu : 0 < u)
    {G H : Subgroup PSL2} (hG : project (T d) ∈ G) (hH : project (T d) ∈ H)
    (sG : AlignmentStrip d G) (sH : AlignmentStrip d H)
    (a : PSL2) (hBoth : G.map (MulAut.conj a).toMonoidHom = H)
    (hT : ∃ b ∈ H, a * project (T d) * a⁻¹ = b * project (T d) * b⁻¹)
    (hL : ∃ b ∈ H, a * project (L t) * a⁻¹ = b * project (L u) * b⁻¹) :
    t = u ∧ a ∈ H ∧ G = H := by
  obtain ⟨b,hb,hT⟩ := hT
  obtain ⟨c,hc,hL⟩ := hL
  let g := b⁻¹ * a
  let y := b⁻¹ * c
  have hy : y ∈ H := H.mul_mem (H.inv_mem hb) hc
  have hconj (v w q : PSL2) (h : a * v * a⁻¹ = q * w * q⁻¹) :
      g * v * g⁻¹ = (b⁻¹ * q) * w * (b⁻¹ * q)⁻¹ := by
    unfold g
    calc
      _ = b⁻¹ * (a * v * a⁻¹) * b := by group
      _ = _ := by rw [h]; group
  have hg : Commute g (project (T d)) := by
    apply mul_inv_eq_iff_eq_mul.mp
    simpa only [inv_mul_cancel,one_mul,inv_one,mul_one] using hconj _ _ _ hT
  have he : g * project (L t) * g⁻¹ = y * project (L u) * y⁻¹ := hconj _ _ _ hL
  obtain ⟨hut,hm⟩ := alignment_bound hd ht hu H hH g y hg he (sH y hy)
  let z := g⁻¹ * y⁻¹ * g
  have ho (v : PSL2) : v ∈ G ↔ g * v * g⁻¹ ∈ H := alignment_inner_orbit hBoth hb v
  have hz : z ∈ G := by
    rw [ho]
    convert H.inv_mem hy using 1
    unfold z
    group
  have he' : g⁻¹ * project (L u) * (g⁻¹)⁻¹ = z * project (L t) * z⁻¹ := by
    unfold z
    calc
      _ = g⁻¹ * y⁻¹ * (y * project (L u) * y⁻¹) * y * g := by group
      _ = _ := by rw [←he]; group
  have htu := (alignment_bound hd hu ht G hG g⁻¹ z hg.inv_left he' (sG z hz)).1
  have hmg := hm htu
  refine ⟨le_antisymm htu hut,?_,?_⟩
  · simpa only [g,mul_inv_cancel_left] using H.mul_mem hb hmg
  · ext v
    rw [ho]
    constructor
    · intro h
      simpa only [mul_assoc,inv_mul_cancel,mul_one,inv_mul_cancel_left]
        using H.mul_mem (H.mul_mem (H.inv_mem hmg) h) hmg
    · exact fun h => H.mul_mem (H.mul_mem hmg h) (H.inv_mem hmg)

/-- On two strict positive openings, independent conjugating elements
for the root and the origin suffice. The ambient conjugacy is itself a
target deck element and even the two original holonomy groups agree. -/
theorem opening_alignment_of_root_and_origin (x y : StrictFiniteTree 0)
    (R : FiniteRealization x.val) (S : FiniteRealization y.val)
    (hx : 2 ≤ x.val.1.numLeaves) (hy : 2 ≤ y.val.1.numLeaves)
    {d t u : ℝ} (hd : 0 < d) (ht : 0 < t) (hu : 0 < u) (a : PSL2)
    (hBoth : (openingFoldHom R.geometry.atlas d).range.map (MulAut.conj a).toMonoidHom =
      (openingFoldHom S.geometry.atlas d).range)
    (hT : ∃ b ∈ (openingFoldHom S.geometry.atlas d).range,
      a * project (T d) * a⁻¹ = b * project (T d) * b⁻¹)
    (hL : ∃ b ∈ (openingFoldHom S.geometry.atlas d).range,
      a * project (L t) * a⁻¹ = b * project (L u) * b⁻¹) :
    t = u ∧ a ∈ (openingFoldHom S.geometry.atlas d).range ∧
      (openingFoldHom R.geometry.atlas d).range = (openingFoldHom S.geometry.atlas d).range ∧
      holonomyGroup R.geometry.atlas = holonomyGroup S.geometry.atlas := by
  obtain ⟨hw,ha,he⟩ := opening_alignment hd ht hu
    (alignment_root_mem R.geometry.atlas d) (alignment_root_mem S.geometry.atlas d)
    (fun _ hb => opening_origin_strip x R hx hd.le hb)
    (fun _ hb => opening_origin_strip y S hy hd.le hb) a hBoth hT hL
  exact ⟨hw,ha,he,opening_recovers_normalized_holonomy R.geometry.atlas hd.le S.geometry.atlas he⟩

end WP.V5.Brownian.BC.OpeningHead
