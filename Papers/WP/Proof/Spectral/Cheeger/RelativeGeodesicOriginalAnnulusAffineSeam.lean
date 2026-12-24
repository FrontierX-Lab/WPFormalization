import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicStraighteningTraceData

/-! The literal original endpoint deck in the annulus frame acts by a
positive dilation or a horizontal translation on the upper half plane. -/

noncomputable section
set_option autoImplicit false
open scoped MatrixGroups UpperHalfPlane
open WP.Geometry.HyperbolicModel WP.V5.Stage1.FermiCollar
open WP.External.ShortLoopStraighteningGeometry

namespace WP.Spectral.RelativeGeodesic

variable {Γ : Subgroup SL(2, ℝ)} [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

private theorem log_height_coordinates_cover (q : ℍ) : logHeightPoint (Real.log q.im) q.re = q := by
  apply UpperHalfPlane.ext_re_im
  · rfl
  · exact Real.exp_log q.im_pos

omit [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] in
private theorem normalized_log_height_deck_affine (P : SL(2, ℝ)) (γ : Γ) (d : ℝ)
    (h : ∀ r s, (γ : SL(2, ℝ)) • (P • logHeightPoint r s) = P • logHeightPoint r (s+d)) :
    ∀ q : ℍ, (P⁻¹ • ((γ : SL(2, ℝ)) • (P • q))).re = 1 * q.re+d ∧
      (P⁻¹ • ((γ : SL(2, ℝ)) • (P • q))).im = 1 * q.im := by
  intro q
  have he := congrArg (fun z : ℍ => P⁻¹ • z) (h (Real.log q.im) q.re)
  rw [log_height_coordinates_cover,inv_smul_smul] at he
  rw [he,one_mul,one_mul]
  exact ⟨rfl,Real.exp_log q.im_pos⟩

omit [DiscreteTopology Γ] in
/-- The same normalized deck relation is affine at every upper
half-plane point. Degenerate written longitudinal scale forces the deck
transformation to be the identity by freeness. -/
theorem affine_of_original_straightening_deck_coordinates (tr : StraighteningTrace)
    (P : SL(2, ℝ)) (γ : Γ)
    (h : ∀ r s, (γ : SL(2, ℝ)) • (P • tr.coordinatePoint r s) =
      P • tr.coordinatePoint r (s+tr.initialCurve.displacement)) :
    ∃ a b : ℝ, 0 < a ∧ ∀ q : ℍ,
      (P⁻¹ • ((γ : SL(2, ℝ)) • (P • q))).re = a*q.re+b ∧
      (P⁻¹ • ((γ : SL(2, ℝ)) • (P • q))).im = a*q.im := by
  cases tr with
  | axial c ell R hR =>
    by_cases he : ell = 0
    · have hf := h 0 0
      simp only [StraighteningTrace.coordinatePoint,StraighteningTrace.initialCurve,he,zero_mul] at hf
      have hg : γ = 1 := IsCancelSMul.eq_one_of_smul
        (show γ • (P • fermiPoint 0 0) = P • fermiPoint 0 0 from hf)
      exact ⟨1,0,zero_lt_one,fun q => by simp only [hg,Subgroup.coe_one,one_smul,inv_smul_smul,one_mul,add_zero,
        and_self]⟩
    · let d := ell*c.displacement
      refine ⟨Real.exp d,0,Real.exp_pos _,?_⟩
      intro q
      let r := (fermiCoordinates q).1
      let s := (fermiCoordinates q).2 / ell
      have hScale : ell*s = (fermiCoordinates q).2 := by
        dsimp only [s]
        rw [mul_comm,div_mul_cancel₀ _ he]
      have hRepr : fermiPoint r (ell*s) = q := by
        rw [hScale]
        exact fermiPoint_coordinates q
      have hQ := congrArg (fun z : ℍ => P⁻¹ • z) (h r s)
      change P⁻¹ • ((γ : SL(2, ℝ)) • (P • fermiPoint r (ell*s))) =
        P⁻¹ • (P • fermiPoint r (ell*(s+c.displacement))) at hQ
      rw [inv_smul_smul,show ell*(s+c.displacement) = ell*s+d by exact mul_add _ _ _,
        fermiPoint_shift,hRepr] at hQ
      rw [hQ,UpperHalfPlane.pos_real_re,UpperHalfPlane.pos_real_im,add_zero]
      exact ⟨rfl,rfl⟩
  | cusp c R hR => exact ⟨1,c.displacement,zero_lt_one,normalized_log_height_deck_affine P γ _ h⟩
  | contractible c terminal hc htc hShrink =>
    exact ⟨1,c.displacement,zero_lt_one,normalized_log_height_deck_affine P γ _ h⟩

variable {C : Set ℍ} {n : ℕ} {f : Fin n → ClosedLoop (ConvexDomain.Space Γ C)}
  {motion : ℕ → CompactCutIsotopy Γ C}

/-- The two actual annular lift seams are identified by one fixed affine
deck action at every motion time. -/
theorem StraighteningAnnulus.normalized_affine_seam (A : StraighteningAnnulus f motion)
    (k : ℕ) (i : Fin n) :
    let L (t s : unitInterval) := (A.frame i)⁻¹ • A.lift k i (t,s)
    ∃ a b : ℝ, 0 < a ∧ ∀ t : unitInterval,
      (L t 1).re = a*(L t 0).re+b ∧ (L t 1).im = a*(L t 0).im := by
  dsimp only
  obtain ⟨a,b,ha,h⟩ := affine_of_original_straightening_deck_coordinates (A.trace i) (A.frame i)
    (A.deck i) (A.deck_coordinates i)
  refine ⟨a,b,ha,fun t => ?_⟩
  have h' := h ((A.frame i)⁻¹ • A.lift k i (t,0))
  rw [smul_inv_smul,← A.seam k i t] at h'
  exact h'

end WP.Spectral.RelativeGeodesic
