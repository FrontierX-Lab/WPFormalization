import Papers.WP.Proof.Geometry.ActualReflectionEvenSLFree

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped UpperHalfPlane MatrixGroups Topology
open Set Metric

namespace WP.Geometry.HyperbolicModel.ConvexDomain

/-- Weak comparison retains points on the original wall. -/
theorem frameReflection_same_side_distance (P : SL(2, ℝ)) (z y : ℍ)
    (hz : 0 ≤ (P⁻¹ • z).re) (hy : 0 ≤ (P⁻¹ • y).re) :
    dist z y ≤ dist z (frameReflection P y) := by
  let a := P⁻¹ • z
  let b := P⁻¹ • y
  have hre : ((UpperHalfPlane.J • b : ℍ) : ℂ).re = -b.re := by
    rw [UpperHalfPlane.coe_J_smul]
    simp
  have him : (UpperHalfPlane.J • b).im = b.im := by
    change ((UpperHalfPlane.J • b : ℍ) : ℂ).im = b.im
    rw [UpperHalfPlane.coe_J_smul]
    simp
  have hcomplex : dist (a : ℂ) (b : ℂ) ≤ dist (a : ℂ) (UpperHalfPlane.J • b : ℍ) := by
    rw [Complex.dist_eq_re_im, Complex.dist_eq_re_im, hre]
    change Real.sqrt ((a.re - b.re)^2 + (a.im - b.im)^2) ≤
      Real.sqrt ((a.re - -b.re)^2 + (a.im - (UpperHalfPlane.J • b).im)^2)
    rw [him]
    apply Real.sqrt_le_sqrt
    have hprod : 0 ≤ a.re * b.re := mul_nonneg hz hy
    nlinarith only [hprod]
  have hnorm : dist a b ≤ dist a (UpperHalfPlane.J • b) := by
    rw [UpperHalfPlane.dist_eq, UpperHalfPlane.dist_eq, him]
    apply mul_le_mul_of_nonneg_left _ (by norm_num : (0 : ℝ) ≤ 2)
    apply Real.arsinh_strictMono.monotone
    exact (div_le_div_iff_of_pos_right (mul_pos (by norm_num)
      (Real.sqrt_pos.mpr (mul_pos a.im_pos b.im_pos)))).mpr hcomplex
  rw [← (isometry_smul ℍ P⁻¹).dist_eq z y,
    ← (isometry_smul ℍ P⁻¹).dist_eq z (frameReflection P y)]
  have heval : P⁻¹ • frameReflection P y = UpperHalfPlane.J • (P⁻¹ • y) := by
    change P⁻¹ • (P • (UpperHalfPlane.J • (P⁻¹ • y))) = _
    exact inv_smul_smul P _
  rw [heval]
  exact hnorm

/-- The tail of a reduced word stays on the original positive side of its preceding wall. -/
lemma wallWord_tail_nonneg (C : Set ℍ) (hc : IsClosed C)
    (hconv : GeodesicallyConvex C) (hgeo : LocallyGeodesicBoundary C)
    (o : ℍ) (ho : o ∈ interior C) (i : BoundaryWall C) (w : List (BoundaryWall C))
    (hw : List.IsChain (· ≠ ·) (i :: w)) (x : ℍ) (hx : x ∈ C) :
    0 ≤ ((wallFrame C o ho i)⁻¹ • (wallWord C o ho w • x)).re := by
  cases w with
  | nil =>
    simpa only [wallWord, List.map_nil, List.prod_nil, one_smul] using
      wall_inside_nonneg C hconv o ho i x hx
  | cons j w =>
    have hh := List.isChain_cons_cons.mp hw
    rcases wallWord_closed_cases C hc hconv hgeo o ho j w hh.2 x hx with
      hout | hfix
    · exact (wallOutside_other_positive C hc hconv hgeo o ho i j hh.1 _ hout).le
    · rw [hfix.2.2]
      exact (wall_point_other_positive C hc hconv hgeo o ho i j hh.1 x hfix.2.1).le

/-- Removing the first actual reduced reflection cannot increase distance from any C point. -/
theorem wallWord_remove_first_distance (C : Set ℍ) (hc : IsClosed C)
    (hconv : GeodesicallyConvex C) (hgeo : LocallyGeodesicBoundary C)
    (o : ℍ) (ho : o ∈ interior C) (i : BoundaryWall C) (w : List (BoundaryWall C))
    (hw : List.IsChain (· ≠ ·) (i :: w)) (p q : ℍ) (hp : p ∈ C) (hq : q ∈ C) :
    dist p (wallWord C o ho w • q) ≤ dist p (wallWord C o ho (i :: w) • q) := by
  have hh := frameReflection_same_side_distance (wallFrame C o ho i) p
    (wallWord C o ho w • q) (wall_inside_nonneg C hconv o ho i p hp)
    (wallWord_tail_nonneg C hc hconv hgeo o ho i w hw q hq)
  simpa only [wallWord, List.map_cons, List.prod_cons, mul_smul,
    wallReflection, reflectionLift_action] using! hh

theorem wallWord_distance_lower (C : Set ℍ) (hc : IsClosed C)
    (hconv : GeodesicallyConvex C) (hgeo : LocallyGeodesicBoundary C)
    (o : ℍ) (ho : o ∈ interior C) (w : List (BoundaryWall C))
    (hw : List.IsChain (· ≠ ·) w) (p q : ℍ) (hp : p ∈ C) (hq : q ∈ C) :
    dist p q ≤ dist p (wallWord C o ho w • q) := by
  induction w with
  | nil => simp only [wallWord, List.map_nil, List.prod_nil, one_smul, le_refl]
  | cons i w ih =>
    exact (ih hw.tail).trans
      (wallWord_remove_first_distance C hc hconv hgeo o ho i w hw p q hp hq)

/-- A nonempty word has a genuine last-wall comparison; it is never replaced by an empty word. -/
theorem wallWord_single_distance_lower (C : Set ℍ) (hc : IsClosed C)
    (hconv : GeodesicallyConvex C) (hgeo : LocallyGeodesicBoundary C)
    (o : ℍ) (ho : o ∈ interior C) (i : BoundaryWall C) (w : List (BoundaryWall C))
    (hw : List.IsChain (· ≠ ·) (i :: w)) (p q : ℍ) (hp : p ∈ C) (hq : q ∈ C) :
    ∃ j : BoundaryWall C,
      dist p (wallReflection C o ho j • q) ≤ dist p (wallWord C o ho (i :: w) • q) := by
  induction w generalizing i with
  | nil =>
    exact ⟨i, by simp only [wallWord, List.map_cons, List.map_nil, List.prod_cons,
      List.prod_nil, mul_one, le_refl]⟩
  | cons j w ih =>
    obtain ⟨k, hk⟩ := ih j hw.tail
    exact ⟨k, hk.trans
      (wallWord_remove_first_distance C hc hconv hgeo o ho i (j :: w) hw p q hp hq)⟩

/-- Every actual generated matrix is bounded below by an actual original stabilizer translate. -/
theorem wallGenerated_distance_lower (Γ : Subgroup SL(2, ℝ)) (C : Set ℍ)
    (hi : Invariant Γ C) (hc : IsClosed C) (hconv : GeodesicallyConvex C)
    (hgeo : LocallyGeodesicBoundary C) (o : ℍ) (ho : o ∈ interior C)
    (A : GL (Fin 2) ℝ) (hA : A ∈ wallGeneratedGroup Γ C o ho)
    (p q : ℍ) (hp : p ∈ C) (hq : q ∈ C) :
    ∃ γ : Γ, dist p (γ • q) ≤ dist p (A • q) := by
  obtain ⟨w, γ, hw, he⟩ := wallGenerated_normal_form Γ C hi hconv o ho A hA
  refine ⟨γ, ?_⟩
  have hh := wallWord_distance_lower C hc hconv hgeo o ho w hw p (γ • q) hp (hi γ q hq)
  simpa only [he, mul_smul, MulAction.compHom_smul_def, Subgroup.smul_def] using! hh

/-- Negative determinant forces a nonempty genuine word and hence a real single-wall bound. -/
theorem wallGenerated_odd_single_distance_lower (Γ : Subgroup SL(2, ℝ)) (C : Set ℍ)
    (hi : Invariant Γ C) (hc : IsClosed C) (hconv : GeodesicallyConvex C)
    (hgeo : LocallyGeodesicBoundary C) (o : ℍ) (ho : o ∈ interior C)
    (A : GL (Fin 2) ℝ) (hA : A ∈ wallGeneratedGroup Γ C o ho) (hd : A.det = -1)
    (p q : ℍ) (hp : p ∈ C) (hq : q ∈ C) :
    ∃ (i : BoundaryWall C) (γ : Γ),
      dist p (wallReflection C o ho i • (γ • q)) ≤ dist p (A • q) := by
  obtain ⟨w, γ, hw, he⟩ := wallGenerated_normal_form Γ C hi hconv o ho A hA
  cases w with
  | nil =>
    have hdet : A.det = 1 := by
      simp only [he, wallWord, List.map_nil, List.prod_nil, one_mul,
        Matrix.SpecialLinearGroup.det_mapGL]
    have hn : (1 : ℝˣ) ≠ -1 := by norm_num
    exact (hn (hdet.symm.trans hd)).elim
  | cons i w =>
    obtain ⟨j, hj⟩ := wallWord_single_distance_lower C hc hconv hgeo o ho i w hw
      p (γ • q) hp (hi γ q hq)
    refine ⟨j, γ, ?_⟩
    simpa only [he, mul_smul, MulAction.compHom_smul_def, Subgroup.smul_def] using! hj

/-- Genuine determinant signs follow from the actual original generators. -/
theorem wallGenerated_det_cases (Γ : Subgroup SL(2, ℝ)) (C : Set ℍ)
    (o : ℍ) (ho : o ∈ interior C) (A : GL (Fin 2) ℝ)
    (hA : A ∈ wallGeneratedGroup Γ C o ho) : A.det = 1 ∨ A.det = -1 := by
  refine Subgroup.closure_induction_left (p := fun (A : GL (Fin 2) ℝ) _ =>
    A.det = 1 ∨ A.det = -1) ?_ ?_ ?_ hA
  · exact Or.inl (map_one _)
  · intro B hB D _ hD
    rcases hB with ⟨i, rfl⟩ | ⟨γ, rfl⟩
    · rw [map_mul, show (wallReflection C o ho i).det = -1 from
        reflectionLift_det (wallFrame C o ho i)]
      rcases hD with hd | hd
      · exact Or.inr (by rw [hd, mul_one])
      · exact Or.inl (by rw [hd, neg_mul_neg, one_mul])
    · simpa only [map_mul, Matrix.SpecialLinearGroup.det_mapGL, one_mul] using hD
  · intro B hB D _ hD
    have hBi := wallGenerators_inv Γ C o ho B hB
    rcases hBi with ⟨i, he⟩ | ⟨γ, he⟩
    · rw [← he, map_mul, show (wallReflection C o ho i).det = -1 from
        reflectionLift_det (wallFrame C o ho i)]
      rcases hD with hd | hd
      · exact Or.inr (by rw [hd, mul_one])
      · exact Or.inl (by rw [hd, neg_mul_neg, one_mul])
    · simpa only [← he, map_mul, Matrix.SpecialLinearGroup.det_mapGL, one_mul] using hD

end WP.Geometry.HyperbolicModel.ConvexDomain
