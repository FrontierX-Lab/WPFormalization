import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPThinLength

/-! Pure descendants from a bounded family of mixed comparisons. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open WP.External.TopPairing (insertionCoeff)

namespace Sparse

variable (P : PsiTheory)

variable {P} {g : ℕ}

theorem sparse_primitive (hg : 3 ≤ g) (H : Samples P g) (d : List ℤ)
    (hp : ∀ i ∈ d, 2 ≤ i) (hd : d.sum = 3 * (g : ℤ) - 3 + d.length) :
    geometricPsi g d = P.psi g d := by
  let e := d.map Int.toNat
  have he : e.map Int.ofNat = d := by
    unfold e
    rw [List.map_map]
    exact List.map_congr_left (fun i hi => Int.toNat_of_nonneg
      (by have := hp i hi; omega)) |>.trans (List.map_id _)
  have hs : (e.sum : ℤ) = d.sum := by
    rw [← he]
    simp
    rfl
  have hl : e.length = d.length := List.length_map _
  have hn : 0 < e.length := by
    by_contra! h
    have h0 : e = [] := List.length_eq_zero_iff.mp (by omega)
    simp [h0] at hs
    omega
  have hit := sparse_all hg H e hn 0 (by unfold dimension; omega)
  simpa [mixedGap,KMZ.mass,backgrounds_zero,backgroundDegrees,signed,defect,he,sub_eq_zero] using
    hit

theorem sparse_psi (hg : 3 ≤ g) (H : Samples P g) (d : List ℤ) :
    geometricPsi g d = P.psi g d := by
  suffices ∀ n, ∀ L : List ℤ, L.length = n → geometricPsi g L = P.psi g L from
    this d.length d rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro L hL
    exact Descendant.reduce P geometricPsi_dilaton g L
      (fun e he => ih e.length (he.trans_eq hL) e rfl) (fun hp hd _ =>
        sparse_primitive hg H L hp hd)

end Sparse

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
