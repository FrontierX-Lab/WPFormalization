import Papers.WP.Proof.Local.MarkedSpatialTrace

/-! Covariance of actual ordered paths. The split vertex contributes a
single sibling covariance that need not vanish. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set
open scoped ENNReal

namespace WP.V5.Brownian.BC.OrdinaryOffspring.MarkedSpatialShape

def edge (u : List ℕ) (z : Site) (x : Fin z.2.1 → ℝ) :=
  ordinarySpatialFirstEdge x (peel u z.1)

theorem siteMoment_eq (r : ℕ) (u : List ℕ) (z : Site) :
    siteMoment r u z =
      ∫ x, |edge u z x| ^ (r+1) ∂actualMarkedOrdinaryDisplacementLaw z.2 := by
  unfold siteMoment slotAt edge
  cases peel u z.1 with
  | nil => simp [ordinarySpatialFirstEdge]
  | cons j p =>
    by_cases hj : j < z.2.1
    · simp only [hj,dite_eq_left,Option.map_some,Option.getD_some,
        ordinarySpatialFirstEdge,slotMoment,slotPower,slotMean]
      exact (integral_eq_lintegral_of_nonneg_ae
        (ae_of_all _ fun x => pow_nonneg (abs_nonneg _) _)
        ((measurable_pi_apply _).abs.pow_const _).aestronglyMeasurable).symm
    · simp [hj,ordinarySpatialFirstEdge]

def siteCov (u v : List ℕ) (z : Site) :=
  ∫ x, edge u z x * edge v z x ∂actualMarkedOrdinaryDisplacementLaw z.2

def pathCov (s : MarkedSpatialShape) (u v : List ℕ) :=
  ((s.sites []).map (siteCov u v)).sum

theorem siteCov_diag (u : List ℕ) (z : Site) :
    siteCov u u z = siteMoment 1 u z := by
  rw [siteMoment_eq]
  simp only [siteCov,show (1 : ℕ) + 1 = 2 from rfl,sq_abs,← pow_two]

theorem pathCov_diag (s : MarkedSpatialShape) (u : List ℕ) :
    s.pathCov u u = s.pathMoment 1 u := by
  rw [pathCov,pathMoment,show siteCov u u = siteMoment 1 u from funext (siteCov_diag u)]

theorem edge_square (u : List ℕ) (z : Site)
    (hz : ordinaryMarkedOffspringWeight z.2 ≠ 0) :
    Integrable (fun x => (edge u z x)^2) (actualMarkedOrdinaryDisplacementLaw z.2) := by
  unfold edge
  cases peel u z.1 with
  | nil => simp [ordinarySpatialFirstEdge]
  | cons j p =>
    by_cases hj : j < z.2.1
    · simpa only [ordinarySpatialFirstEdge,hj,dite_eq_left,
        show (1 : ℕ) + 1 = 2 from rfl,sq_abs] using slotPower_integrable 1 z.2 hz ⟨j,hj⟩
    · simp [hj,ordinarySpatialFirstEdge]

theorem siteCov_abs (u v : List ℕ) (z : Site)
    (hz : ordinaryMarkedOffspringWeight z.2 ≠ 0) :
    |siteCov u v z| ≤ siteMoment 1 u z + siteMoment 1 v z := by
  have hi := edge_square u z hz
  have hj := edge_square v z hz
  rw [siteMoment_eq,siteMoment_eq,siteCov]
  simp only [show (1 : ℕ) + 1 = 2 from rfl,sq_abs]
  rw [← integral_add hi hj]
  apply (abs_integral_le_integral_abs).trans
  apply integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _) (hi.add hj)
  filter_upwards with x
  change |edge u z x * edge v z x| ≤ edge u z x ^ 2 + edge v z x ^ 2
  exact abs_le.mpr ⟨by nlinarith [sq_nonneg (edge u z x + edge v z x)],
    by nlinarith [sq_nonneg (edge u z x - edge v z x)]⟩

private theorem siteCov_shift (s : MarkedSpatialShape) (u v a : List ℕ) :
    ((s.sites a).map (siteCov u v)).sum =
      s.pathCov (peel u a) (peel v a) := by
  unfold pathCov
  induction s generalizing u v a with
  | node m q ih =>
    have hh (i : Fin m.1) :
        (((q i).sites (a ++ [i.val])).map (siteCov u v)).sum =
          (((q i).sites ([] ++ [i.val])).map (siteCov (peel u a) (peel v a))).sum := by
      rw [ih i u v,ih i (peel u a)]
      simp only [peel,List.foldl_append,List.foldl_nil]
    simp only [sites,List.map_cons,List.sum_cons,List.map_flatten,List.sum_flatten,
      List.map_ofFn,Function.comp_def,hh]
    rfl

theorem pathCov_node (m : ℕ × ℕ) (q : Fin m.1 → MarkedSpatialShape) (u v : List ℕ) :
    (node m q).pathCov u v = siteCov u v ([],m) +
      ∑ i : Fin m.1, (q i).pathCov (ordinarySpatialBranchSuffix i.val u)
        (ordinarySpatialBranchSuffix i.val v) := by
  rw [pathCov,sites,List.map_cons,List.sum_cons,List.map_flatten,List.sum_flatten]
  simp only [List.map_ofFn,Function.comp_def,siteCov_shift,List.sum_ofFn]
  rfl

theorem pathCov_nil_left (s : MarkedSpatialShape) (u : List ℕ) :
    s.pathCov [] u = 0 := by
  have h : siteCov [] u = fun _ => 0 := by
    funext z
    simp [siteCov,edge,peel_nil,ordinarySpatialFirstEdge]
  rw [pathCov,h]
  simp

theorem pathCov_nil_right (s : MarkedSpatialShape) (u : List ℕ) :
    s.pathCov u [] = 0 := by
  have h : siteCov u [] = fun _ => 0 := by
    funext z
    simp [siteCov,edge,peel_nil,ordinarySpatialFirstEdge]
  rw [pathCov,h]
  simp

theorem pathCov_same (m : ℕ × ℕ) (q : Fin m.1 → MarkedSpatialShape)
    (i : Fin m.1) (u v : List ℕ) :
    (node m q).pathCov (i.val :: u) (i.val :: v) =
      slotMoment 1 ⟨m,i⟩ + (q i).pathCov u v := by
  rw [pathCov_node,Finset.sum_eq_single i]
  · have he : siteCov (i.val :: u) (i.val :: v) ([],m) =
        siteCov (i.val :: u) (i.val :: u) ([],m) := by
      simp [siteCov,edge,peel,ordinarySpatialFirstEdge]
    rw [he,siteCov_diag]
    simp [siteMoment,slotAt,peel,ordinarySpatialBranchSuffix]
  · intro j _ hji
    simp [ordinarySpatialBranchSuffix,show i.val ≠ j.val from
      fun h => hji (Fin.ext h).symm,pathCov_nil_left]
  · simp

theorem pathCov_split (m : ℕ × ℕ) (q : Fin m.1 → MarkedSpatialShape)
    (i j : Fin m.1) (u v : List ℕ)
    (hij : i ≠ j) (hm : ordinaryMarkedOffspringWeight m ≠ 0) :
    |(node m q).pathCov (i.val :: u) (j.val :: v)| ≤
      slotMoment 1 ⟨m,i⟩ + slotMoment 1 ⟨m,j⟩ := by
  rw [pathCov_node,Finset.sum_eq_zero,add_zero]
  · simpa [siteMoment,slotAt,peel] using
      siteCov_abs (i.val :: u) (j.val :: v) ([],m) hm
  · intro l _
    by_cases hi : i.val = l.val
    · have hj : j.val ≠ l.val := fun h => hij (Fin.ext (hi.trans h.symm))
      simp [ordinarySpatialBranchSuffix,hj,pathCov_nil_right]
    · simp [ordinarySpatialBranchSuffix,hi,pathCov_nil_left]

end WP.V5.Brownian.BC.OrdinaryOffspring.MarkedSpatialShape
