import Papers.WP.Proof.Local.GenuineCutModuli.OriginalCutKernelPeriods
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualSingletonCutCollapse
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualSingleCuffTreeReadout

/-! A primitive original integer twist is chamberwise inner for the whole
native cut. The trivial cocycle on every other original cuff is read from
the actual singleton collapse of the lifted cut tree. -/

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

open Function Set
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Local.CutTree

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation
open WP.V5.Local.BorderedSource WP.V5.Local.Joint

variable (Γ : SurfaceGroup) {r : ℕ} (cut : Fin r → PSLAxis Γ) (i : Fin r)
  (hS : IsSimpleCut Γ cut) (C : CutSides (cut i))

local notation "B" => (fun _ : Fin 1 => cut i)
local notation "L" => (actualSingleCutComponentEquiv Γ (cut i)) C.left
local notation "R" => (actualSingleCutComponentEquiv Γ (cut i)) C.right
local notation "collapse" => original_singleton_cut_collapse Γ cut i
local notation "V" => Vertex Γ cut

include hS in
/-- Fixing the left original side and conjugating the right original side
by a primitive deck power supplies all original lifted chamber frames. -/
theorem exists_original_singleton_integer_kernel_frame
    (f : MulAut (Deck Γ)) (m : ℤ)
    (hL : ∀ d : FN.componentStabilizer (cut i) C.left, f d.val = d.val)
    (hR : ∀ d : FN.componentStabilizer (cut i) C.right,
      f d.val = (cut i).deck^m*d.val*((cut i).deck^m)⁻¹) :
    ∃ q : Vertex Γ B → Deck Γ, q L = 1 ∧ q R = (cut i).deck^m ∧
      (∀ (v : V) (d : Deck Γ), d • v = v → f d = q (collapse v)*d*(q (collapse v))⁻¹) ∧
      ∀ (v w : V) (_hne : v ≠ w) (Z : LiftedWall Γ cut)
        (_hv : Z.val ⊆ frontier (componentRegion Γ cut v))
        (_hw : Z.val ⊆ frontier (componentRegion Γ cut w))
        (j : Fin r) (d : Deck Γ), Z.val = (originalLiftedWall Γ cut j d).val →
          j ≠ i → (q (collapse v))⁻¹*q (collapse w) = 1 := by
  classical
  obtain ⟨_,hLR,_,_,hCover,_,_⟩ := actual_single_cuff_tree_readout Γ (cut i) C (hS.1 i)
  have hStart (x : Vertex Γ B) (p : Deck Γ)
      (hX : ∀ d : Deck Γ, d • x = x → f d = p*d*p⁻¹) (b : Deck Γ) :
      ∀ d : Deck Γ, d • (b • x) = b • x →
        f d = (f b*p*b⁻¹)*d*(f b*p*b⁻¹)⁻¹ := by
    intro d hd
    let e := b⁻¹*d*b
    have hE : e • x = x := by
      change (b⁻¹*d*b) • x = x
      rw [mul_smul,mul_smul,hd,inv_smul_smul]
    have hD : d = b*e*b⁻¹ := by dsimp only [e]; group
    calc
      f d = f (b*e*b⁻¹) := congrArg f hD
      _ = f b*f e*(f b)⁻¹ := by simp only [map_mul,map_inv]
      _ = _ := by rw [hX e hE]; dsimp only [e]; group
  have hLF (d : Deck Γ) (hd : d • L = L) : f d = (1 : Deck Γ)*d*(1 : Deck Γ)⁻¹ := by
    have hh : d ∈ MulAction.stabilizer (Deck Γ) L := hd
    rw [actualSingleCutComponentEquiv_stabilizer Γ (cut i) C.left] at hh
    simpa only [one_mul,inv_one,mul_one] using hL ⟨d,hh⟩
  have hRF (d : Deck Γ) (hd : d • R = R) :
      f d = (cut i).deck^m*d*((cut i).deck^m)⁻¹ := by
    have hh : d ∈ MulAction.stabilizer (Deck Γ) R := hd
    rw [actualSingleCutComponentEquiv_stabilizer Γ (cut i) C.right] at hh
    exact hR ⟨d,hh⟩
  have hSome (x : Vertex Γ B) :
      ∃ p : Deck Γ, ∀ d : Deck Γ, d • x = x → f d = p*d*p⁻¹ := by
    rcases hCover x with ⟨b,rfl⟩ | ⟨b,rfl⟩
    · exact ⟨_,hStart L 1 hLF b⟩
    · exact ⟨_,hStart R ((cut i).deck^m) hRF b⟩
  choose P hP using hSome
  let q (x : Vertex Γ B) := if x = L then 1 else if x = R then (cut i).deck^m else P x
  have hQ (x : Vertex Γ B) (d : Deck Γ) (hd : d • x = x) : f d = q x*d*(q x)⁻¹ := by
    by_cases hx : x = L
    · subst x
      simpa only [q,ite_true] using hLF d hd
    · by_cases hy : x = R
      · subst x
        simpa only [q,ite_eq_right (Ne.symm hLR.ne),ite_true] using hRF d hd
      · simpa only [q,ite_eq_right hx,ite_eq_right hy] using hP x d hd
  refine ⟨q,by simp only [q,ite_true],by simp only [q,ite_eq_right (Ne.symm hLR.ne),ite_true],?_,?_⟩
  · intro v d hd
    exact hQ (collapse v) d ((original_singleton_cut_collapse_equivariant Γ cut i d v).symm.trans
      (congrArg collapse hd))
  · intro v w hne Z hv hw j d hZ hji
    have hC := (original_singleton_cut_collapse_shared_wall Γ cut i hS hne Z hv hw j d hZ).1 hji
    rw [hC,inv_mul_cancel]

end WP.V5.Local.CutTree
