import Papers.WP.Proof.Local.TightPowerCylinder
import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.SimpleWaistBorel
import Papers.WP.Proof.Local.CoreMarking.Geometry

/-! Cutting an axis at a repeated point on the cylinder of a primitive class.
A shortest counterexample would split into two strictly shorter words. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.GenuineChildCut.TightFill
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.FN WP.V5.Local.Joint
open WP.V5.Local.BasedCarrier WP.V5.Local.CoreMarking
open WP.V5.Local.ConformalWitness.ScreenedFiniteCap

variable {Λ Δ : SurfaceGroup} (M : Cover Λ Δ)

def ShortSpectrum (Λ : SurfaceGroup) : Prop := ∀ b : ℝ,
  {x | ∃ d : Deck Λ, 0 < physicalLength (d : PSL2) ∧ physicalLength (d : PSL2) = x ∧ x ≤ b}.Finite

def Axes : Prop := ∀ d : Deck Λ, IsAxial (M.deck d : PSL2) → IsAxial (d : PSL2)

theorem length_le_move (a : PSL2) (z : ℍ) : physicalLength a ≤ dist z (a • z) :=
  csInf_le ⟨0, by rintro _ ⟨y, rfl⟩; exact dist_nonneg⟩ ⟨z, rfl⟩

theorem lower_zero (a : PSL2) : 0 ≤ physicalLength a := by
  apply le_csInf (range_nonempty _)
  rintro _ ⟨z, rfl⟩
  exact dist_nonneg

theorem signed_bound (a : Deck Δ) (L b : ℝ) (hL : 0 < L)
    (h : ∀ (k : ℕ) (d : Deck Λ), M.deck d = a ^ k → physicalLength (d : PSL2) < b →
      (k : ℝ) * L ≤ physicalLength (d : PSL2))
    (j : ℤ) (u : Deck Λ) (he : M.deck u = a ^ j)
    (hu : physicalLength (u : PSL2) < b) : (j : ℝ) * L ≤ physicalLength (u : PSL2) := by
  by_cases hj : 0 ≤ j
  · have hj' : (j.toNat : ℤ) = j := Int.toNat_of_nonneg hj
    have hs := h j.toNat u (by rw [he, ← zpow_natCast, hj']) hu
    rwa [show (j : ℝ) = j.toNat by exact_mod_cast hj'.symm]
  exact (mul_nonpos_of_nonpos_of_nonneg (by exact_mod_cast (not_le.mp hj).le)
    hL.le).trans (lower_zero _)

theorem segment_split (a : Deck Δ) (k : ℕ) (L : ℝ)
    (d u : Deck Λ) (j : ℤ) (hd : M.deck d = a ^ k) (hu : M.deck u = a ^ j)
    (f : ℝ → ℍ) (hf : Isometry f) (T : ℝ)
    (ht : ∀ t, (d : PSL2) • f t = f (t + T))
    (h : ∀ (i : ℤ) (v : Deck Λ), M.deck v = a ^ i → physicalLength (v : PSL2) < T →
      (i : ℝ) * L ≤ physicalLength (v : PSL2))
    {s t : ℝ} (hs : s ∈ Ico 0 T) (ht' : t ∈ Ico 0 T) (hst : s < t)
    (he : (u : PSL2) • f s = f t) : (k : ℝ) * L ≤ T := by
  let v := d * u⁻¹
  have hv : M.deck v = a ^ ((k : ℤ) - j) := by
    rw [zpow_sub, zpow_natCast, ← hd, ← hu]
    simp [v]
  have he' : (v : PSL2) • f t = f (s + T) := by
    rw [← he]
    change ((d : PSL2) * (u : PSL2)⁻¹) • _ = _
    rw [mul_smul, inv_smul_smul, ht]
  have hb : physicalLength (u : PSL2) ≤ t - s :=
    (length_le_move _ (f s)).trans_eq (by
      rw [he, hf.dist_eq, Real.dist_eq, abs_of_neg (by linarith)]
      ring)
  have hc : physicalLength (v : PSL2) ≤ s + T - t :=
    (length_le_move _ (f t)).trans_eq (by
      rw [he', hf.dist_eq, Real.dist_eq, abs_of_neg (by linarith [hs.1,ht'.2])]
      ring)
  have hj := (h j u hu (hb.trans_lt (by linarith [hs.1,ht'.2]))).trans hb
  have hk := (h _ v hv (hc.trans_lt (by linarith))).trans hc
  push_cast at hk
  linarith

theorem power_bound (hfin : ShortSpectrum Λ) (hax : Axes M) (a : Deck Δ)
    (ha : a ≠ 1) (hcap : ∀ k : ℕ, 0 < k → IsAxial ((a ^ k : Deck Δ) : PSL2))
    (L : ℝ) (hL : 0 < L)
    (hmin : ∀ u, M.deck u = a → L ≤ physicalLength (u : PSL2))
    (m : ℕ) (v : Deck Λ) (hv : M.deck v = a ^ m) :
    (m : ℝ) * L ≤ physicalLength (v : PSL2) := by
  classical
  by_contra! hbad
  let B := physicalLength (v : PSL2)
  let S := {x : ℝ | x ≤ B ∧ ∃ (k : ℕ) (d : Deck Λ), M.deck d = a ^ k ∧
    physicalLength (d : PSL2) = x ∧ x < (k : ℝ) * L}
  have pos {x : ℝ} {k : ℕ} {d : Deck Λ} (hd : M.deck d = a ^ k)
      (he : physicalLength (d : PSL2) = x) (h : x < (k : ℝ) * L) :
      0 < k ∧ M.deck d ≠ 1 := by
    have hk : 0 < k := by
      by_contra! hn
      rw [show k = 0 by omega, Nat.cast_zero, zero_mul] at h
      exact (lower_zero _).not_gt (he.trans_lt h)
    exact ⟨hk, fun e => ha (Δ.property.2 a k hk (hd.symm.trans e))⟩
  have axial (k : ℕ) (d : Deck Λ) (hd : M.deck d = a ^ k) (hk : 0 < k) :
      IsAxial (d : PSL2) := hax d (by rw [hd]; exact hcap k hk)
  have hint : S.Finite := by
    apply (hfin B).subset
    rintro x ⟨hx,k,d,hd,he,hl⟩
    obtain ⟨g,hg,u,hu,ht⟩ := axial k d hd (pos hd he hl).1
    exact ⟨d,hu.trans_eq (pslWaistLength_eq_period _ g hg u hu ht).symm,he,hx⟩
  have hb : B ∈ S := ⟨le_rfl,m,v,hv,rfl,hbad⟩
  obtain ⟨T,hT,hlt⟩ := Finset.exists_min_image hint.toFinset id
    ⟨B, hint.mem_toFinset.mpr hb⟩
  obtain ⟨hTB,k,d,hd,he,hl⟩ := hint.mem_toFinset.mp hT
  have hk := (pos hd he hl).1
  have hk' : 2 ≤ k := by
    by_contra! hn
    rw [show k = 1 by omega, pow_one] at hd
    have hh := hmin d hd
    rw [show k = 1 by omega, Nat.cast_one, one_mul] at hl
    exact hl.not_ge (hh.trans_eq he)
  obtain ⟨f,hf,t,ht,htrans⟩ := axial k d hd hk
  have htt : t = T := (pslWaistLength_eq_period _ f hf _ ht htrans).symm.trans he
  clear he
  subst T
  have hs : ∀ (i : ℤ) (u : Deck Λ), M.deck u = a ^ i → physicalLength (u : PSL2) < t →
      (i : ℝ) * L ≤ physicalLength (u : PSL2) := by
    apply signed_bound M a L t hL
    intro i u hu hou
    by_contra! hbu
    exact hou.not_ge (hlt _ (hint.mem_toFinset.mpr
      ⟨hou.le.trans hTB,i,u,hu,rfl,hbu⟩))
  have hh : M.develop (f t) = ((a ^ k : Deck Δ) : PSL2) • M.develop (f 0) := by
    simpa only [htrans, zero_add, hd] using M.equivariant d (f 0)
  obtain ⟨r,hr,s,hs',hne,j,u,hu,hf'⟩ :=
    cylinder_hit M a k hk' (hcap k hk) f hf.continuous t ht hh
  apply hl.not_ge
  rcases lt_or_gt_of_ne hne with h | h
  · exact segment_split M a k L d u j hd hu f hf t htrans hs hr hs' h hf'
  exact segment_split M a k L d u⁻¹ (-j) hd (by rw [map_inv, hu, zpow_neg])
    f hf t htrans hs hs' hr h (by rw [Subgroup.coe_inv, ← hf', inv_smul_smul])

end WP.V5.GenuineChildCut.TightFill
