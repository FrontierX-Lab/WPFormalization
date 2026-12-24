import Papers.WP.Proof.Geometry.ActualReflectionWordPingPong
import Papers.WP.Proof.Geometry.ActualNativeCyclicFaces.PrimitiveStabilizer
import Papers.WP.Proof.Geometry.ActualConvexBoundaryStabilizers
import Papers.WP.Proof.Geometry.ActualCyclicCollarH1.ActualCyclicFermiDescent
import Papers.WP.Proof.Geometry.ParabolicRoot

/-! A half-infinite Fermi period of an outward core wall is embedded in the
same quotient. No bound on the radius is needed on the exterior side. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false

namespace WP.V5.Spectral.FunnelModes
open Set WP.Geometry.HyperbolicModel Axial Axial.Classification Axial.CyclicCoordinates
open WP.Geometry.HyperbolicModel.ConvexDomain Axial.PrimitiveRoots
open WP.V5.Stage1.FermiCollar
open scoped UpperHalfPlane MatrixGroups

/-- The positive Fermi side is the physical exterior when the invariant core
lies on the negative side of the primitive's frame. Distinct translated
walls have disjoint complete exteriors, and the stabilizer translates by
whole periods only. -/
theorem exterior_fermi_periodCell_injective
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (C : Set ℍ) (hc : IsClosed C) (hconv : GeodesicallyConvex C)
    (hgeo : LocallyGeodesicBoundary C) (hInv : Invariant Γ C)
    (o : ℍ) (ho : o ∈ interior C) (gamma : Γ)
    (hgamma : 2 < |Matrix.trace (gamma : SL(2, ℝ)).val|)
    (hprim : ∀ η : Γ, ∀ m : ℕ, 2 ≤ m → η ^ m ≠ gamma)
    (hAxis : range (conjugateAxis (conjugator gamma hgamma)) ⊆ frontier C)
    (hSide : ((conjugator gamma hgamma)⁻¹ • o).re < 0) :
    InjOn (OrbitSurface.projection Γ)
      ((axialFermiChart (gamma : SL(2, ℝ)) hgamma).symm '' (Ioi (0 : ℝ) ×ˢ Ico (0 : ℝ) 1)) := by
  let A := conjugator gamma hgamma
  let P := A * quarterTurn
  let i : BoundaryWall C := ⟨range (conjugateAxis A), A, rfl, hAxis⟩
  let e := axialFermiChart (gamma : SL(2, ℝ)) hgamma
  let s := translationLength (gamma : SL(2, ℝ))
  have hs : 0 < s := translationLength_pos _ hgamma
  have hFrame (p : ℝ × ℝ) : e.symm p = A • fermiPoint p.1 (s * p.2) := by
    apply e.injective
    rw [Homeomorph.apply_symm_apply]
    exact (axialFermiChart_frame _ hgamma p).symm
  have hPaxis : range (conjugateAxis P) = i.val :=
    WP.Geometry.HyperbolicCollar.range_conjugateAxis_quarterTurn A
  have hPpos : 0 < (P⁻¹ • o).re := by
    simpa only [P, mul_inv_rev, mul_smul] using quarterTurn_inv_positive (A⁻¹ • o) hSide
  have hOutside (p : ℝ × ℝ) (hp : 0 < p.1) : e.symm p ∈ wallOutside C o ho i := by
    have h' : 0 < (fermiPoint p.1 (s * p.2)).re := by
      change 0 < Real.exp (s * p.2) * Real.sinh p.1 / Real.cosh p.1
      exact div_pos (mul_pos (Real.exp_pos _) (Real.sinh_pos_iff.mpr hp)) (Real.cosh_pos _)
    have h0 : quarterTurn⁻¹ 0 0 = 0 := by rw [quarterTurn_inv_val]; rfl
    have h1 : quarterTurn⁻¹ 1 1 = 0 := by rw [quarterTurn_inv_val]; rfl
    obtain ⟨he, hpos⟩ := antidiagonal_re quarterTurn⁻¹ h0 h1 (fermiPoint p.1 (s * p.2))
    have hpout : (P⁻¹ • (e.symm p)).re < 0 := by
      rw [hFrame, show P = A * quarterTurn from rfl, mul_inv_rev, mul_smul, inv_smul_smul, he]
      exact div_neg_of_neg_of_pos (neg_lt_zero.mpr h') hpos
    exact (same_axis_positive_negative_iff P (wallFrame C o ho i)
      (hPaxis.trans (wallFrame_spec C o ho i).1.symm) o hPpos
      (wallFrame_spec C o ho i).2 (e.symm p)).mp hpout
  have hTranslation (r : ℝ) : (gamma : SL(2, ℝ)) • conjugateAxis A r = conjugateAxis A (r + s) :=
    hyperbolicAxis_translates _ hgamma r
  intro x hx y hy hxy
  obtain ⟨p, hp, rfl⟩ := hx
  obtain ⟨q, hq, rfl⟩ := hy
  obtain ⟨η, hη⟩ := (OrbitSurface.projection_eq_iff Γ _ _).mp hxy
  have hηout := (wallOutside_covariant Γ C hInv hconv o ho η i _).mpr (hOutside p hp.1)
  change (η : SL(2, ℝ)) • e.symm p ∈ wallOutside C o ho (wallTranslate Γ C hInv η i) at hηout
  change (η : SL(2, ℝ)) • e.symm p = e.symm q at hη
  rw [hη] at hηout
  have hWall : wallTranslate Γ C hInv η i = i := by
    by_contra hne
    exact (wallOutside_pairwise_disjoint C hc hconv hgeo o ho hne).le_bot
      ⟨hηout, hOutside q hq.1⟩
  have hPres (r : ℝ) : (η : SL(2, ℝ)) • conjugateAxis A r ∈ range (conjugateAxis A) := by
    have hel := congrArg Subtype.val hWall
    change (fun z : ℍ => (η : SL(2, ℝ)) • z) '' range (conjugateAxis A) =
      range (conjugateAxis A) at hel
    rw [← hel]
    exact ⟨_, mem_range_self r, rfl⟩
  obtain ⟨w,hw⟩ := shift_of_line_preserved Γ (conjugateAxis A) (isometry_conjugateAxis A) η hPres
  have hComm : Commute η gamma := by
    show η * gamma = gamma * η
    apply IsCancelSMul.right_cancel _ _ (conjugateAxis A 0)
    change ((η : SL(2, ℝ)) * (gamma : SL(2, ℝ))) • conjugateAxis A 0 =
      ((gamma : SL(2, ℝ)) * (η : SL(2, ℝ))) • conjugateAxis A 0
    rw [mul_smul, mul_smul, hTranslation, hw, hw, hTranslation]
    congr 1
    ring
  obtain ⟨n, hn⟩ := (commute_iff_zpow_of_primitive_root Γ gamma gamma hgamma hprim 1
    (by norm_num) (by rw [pow_one]) η).mp hComm
  have heq := axialFermiChart_zpow (gamma : SL(2, ℝ)) hgamma n (e.symm p)
  change e (((gamma : SL(2, ℝ)) ^ n) • e.symm p) = _ at heq
  have hEtaVal : (η : SL(2, ℝ)) = (gamma : SL(2, ℝ)) ^ n := by
    exact_mod_cast hn
  rw [← hEtaVal, hη] at heq
  change e (e.symm q) = ((e (e.symm p)).1, (e (e.symm p)).2 + (n : ℝ)) at heq
  simp only [Homeomorph.apply_symm_apply] at heq
  have htheta : q.2 = p.2 + (n : ℝ) := congrArg Prod.snd heq
  have hlo : (-1 : ℝ) < (n : ℝ) := by linarith [hp.2.2, hq.2.1]
  have hhi : (n : ℝ) < 1 := by linarith [hp.2.1, hq.2.2]
  have hn0 : n = 0 := by
    have ha : (-1 : ℤ) < n := by exact_mod_cast hlo
    have hb : n < 1 := by exact_mod_cast hhi
    omega
  rw [hn0, zpow_zero] at hEtaVal
  rwa [hEtaVal, one_smul] at hη

open Axial.Uniqueness WP.Geometry.HyperbolicBoundary

/-- An unoriented hyperbolic cuff admits an orientation whose positive
Fermi normal points outside the core. Inversion preserves the physical
axis and reverses its unit-speed direction. -/
theorem exists_outward_cuff_orientation
    (Γ : Subgroup SL(2, ℝ)) (C : Set ℍ) (o : ℍ) (ho : o ∈ interior C)
    (γ : Γ) (hγ : 2 < |Matrix.trace (γ : SL(2, ℝ)).val|)
    (hAxis : range (conjugateAxis (conjugator γ hγ)) ⊆ frontier C) :
    ∃ η : Γ, ∃ hη : 2 < |Matrix.trace (η : SL(2, ℝ)).val|,
      (η = γ ∨ η = γ⁻¹) ∧
      range (conjugateAxis (conjugator η hη)) = range (conjugateAxis (conjugator γ hγ)) ∧
      ((conjugator η hη)⁻¹ • o).re < 0 := by
  let P := conjugator γ hγ
  have hSide (Q : SL(2, ℝ)) (hQ : range (conjugateAxis Q) ⊆ frontier C) :
      (Q⁻¹ • o).re ≠ 0 := by
    intro h
    exact disjoint_interior_frontier.le_bot ⟨ho, hQ ((frame_axis_iff Q o).mpr h)⟩
  rcases lt_or_gt_of_ne (hSide P hAxis) with hneg | hpos
  · exact ⟨γ, hγ, Or.inl rfl, rfl, hneg⟩
  have hγinv : 2 < |Matrix.trace (γ⁻¹ : Γ).val.val| := by
    simpa only [Subgroup.coe_inv, Axial.Uniqueness.trace_inv] using hγ
  let Q := conjugator (γ⁻¹ : Γ) hγinv
  let b (t : ℝ) := conjugateAxis P (-t)
  let L := translationLength (γ : SL(2, ℝ))
  have hL : 0 < L := translationLength_pos _ hγ
  have hb : Isometry b := (isometry_conjugateAxis P).comp
    (Isometry.of_dist_eq (fun s t : ℝ => by simp only [dist_neg_neg]))
  have htrans (t : ℝ) : (γ⁻¹ : Γ).val • b t = b (t + L) :=
    inverse_axis_translates _ _ _ (hyperbolicAxis_translates _ hγ) t
  obtain ⟨d, hd⟩ := axis_eq_shift (γ⁻¹ : Γ).val hγinv b hb L hL htrans
  change ∀ t : ℝ, b t = conjugateAxis Q (t + d) at hd
  have hrange : range (conjugateAxis Q) = range (conjugateAxis P) := by
    ext z
    constructor
    · rintro ⟨t, rfl⟩
      refine ⟨-(t - d), ?_⟩
      simpa [b, sub_add_cancel] using hd (t - d)
    · rintro ⟨t, rfl⟩
      refine ⟨-t + d, ?_⟩
      simpa [b] using (hd (-t)).symm
  refine ⟨γ⁻¹, hγinv, Or.inr rfl, hrange, ?_⟩
  by_contra! h
  have hQpos : 0 < (Q⁻¹ • o).re :=
    lt_of_le_of_ne h (hSide Q (hrange.symm ▸ hAxis)).symm
  obtain ⟨h01, h10⟩ := same_axis_positive_diagonal P Q hrange.symm o hpos hQpos
  let M := Q⁻¹ * P
  have hMap (t : ℝ) : M • axis (-t) = axis (t + d) := by
    have h := congrArg (fun z : ℍ => Q⁻¹ • z) (hd t)
    simpa only [b, conjugateAxis, mul_smul, inv_smul_smul, M] using h
  have he (t : ℝ) : -t + Real.log (M 0 0 ^ 2) = t + d :=
    isometry_axis.injective
      ((smul_axis_of_offDiagonal_zero M h01 h10 (-t)).symm.trans (hMap t))
  linarith [he 0, he 1]

end WP.V5.Spectral.FunnelModes
