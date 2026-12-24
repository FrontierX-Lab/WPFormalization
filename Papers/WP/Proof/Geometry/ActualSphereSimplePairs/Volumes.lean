import Papers.WP.Proof.Geometry.ActualSphereSimplePairs.Catalogue
import Papers.WP.Proof.Combinatorics.CutBoundary.Volume
import Papers.WP.Proof.Combinatorics.CarrierCut.Counts
import Papers.WP.Proof.Coefficients.V5BoundaryGraphCoefficient.Definitions

/-! Actual physical component WP volumes in the original EGF normalization.
Every cusp factorial and physical cuff is retained. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped Classical BigOperators
universe u v
namespace WP.V5.SphereSimple
open WP.External WP.V5.Local.CutSlot WP.V5.Stage1.CutBoundary
open WP.V5.Stage1.BoundaryGraph WP.Task2.CoefficientsWindows
variable {n : ℕ} (q : Fin n → Fin 3)

def middleLab : Fin 2 ≃ CarrierSide (pathCut q) 0 where
  toFun i := ⟨(i,0),rfl⟩
  invFun p := p.val.1
  left_inv _ := rfl
  right_inv p := by
    apply Subtype.ext
    change (p.val.1,(0 : Fin 2))=p.val
    have hp : p.val.2=0 := by
      by_contra h
      have hbad : p.val.1.succ=0 := by simpa only [pathCut,h,ite_false] using p.property
      exact Fin.succ_ne_zero _ hbad
    exact Prod.ext rfl hp.symm

def leafLab (e : Fin 2) : Fin 1 ≃ CarrierSide (pathCut q) e.succ where
  toFun _ := ⟨(e,1),rfl⟩
  invFun _ := 0
  left_inv _ := Subsingleton.elim _ _
  right_inv p := by
    have hs : p.val.2=1 := by
      by_contra h
      have h0 : p.val.2=0 := by omega
      have hbad : (0 : Fin 3)=e.succ := by simpa only [pathCut,h0,ite_true] using p.property
      exact Fin.succ_ne_zero _ hbad.symm
    have he : p.val.1=e := by
      apply Fin.succ_injective
      simpa [pathCut,hs] using p.property
    exact Subtype.ext (Prod.ext he.symm hs.symm)

theorem component_boundary_coefficient {P : WP.PsiTheory}
    (G : WeilPeterssonGeometry.{u,v} P) {r k : ℕ} (D : MulticurveCutData n r)
    (c : Fin D.components) (lab : Fin k ≃ CarrierSide D c)
    (x : Fin r → ℝ) (hx : ∀ e, 0 ≤ x e)
    (hs : WP.Stable (D.genus c) (D.boundaryCount c)) :
    wpVolume G (D.genus c) (D.boundaryCount c) (D.boundaryLengths x c) =
      ((2*Real.pi^2)^WP.dimension (D.genus c) (k+cuspCount D c)*
        ((cuspCount D c).factorial : ℝ))*
      boundaryCoefficient P G (D.genus c) k (physicalSlotLengths D c lab x) (cuspCount D c) := by
  have hcount : k+cuspCount D c=D.boundaryCount c := by
    simpa only [Fintype.card_fin] using Fintype.card_congr (boundaryOrdering D c lab)
  have hstable : WP.Stable (D.genus c) (k+cuspCount D c) := by rw [hcount]; exact hs
  rw [actual_cut_component_volume P G D c lab x hx hs]
  unfold boundaryCoefficient
  rw [ite_eq_left hstable]
  have hden : ((2*Real.pi^2)^WP.dimension (D.genus c) (k+cuspCount D c)*
      ((cuspCount D c).factorial : ℝ)) ≠ 0 := by positivity
  exact (mul_div_cancel₀ _ hden).symm

theorem path_middle_volume {P : WP.PsiTheory} (G : WeilPeterssonGeometry.{u,v} P)
    (hs : ∀ c, WP.Stable 0 ((pathCut q).boundaryCount c))
    (x : Fin 2 → ℝ) (hx : ∀ e, 0 ≤ x e) :
    wpVolume G 0 ((pathCut q).boundaryCount 0) ((pathCut q).boundaryLengths x 0) =
      ((2*Real.pi^2)^WP.dimension 0 (2+cuspCount (pathCut q) 0)*
        ((cuspCount (pathCut q) 0).factorial : ℝ))*
      boundaryCoefficient P G 0 2 x (cuspCount (pathCut q) 0) :=
  component_boundary_coefficient G (pathCut q) 0 (middleLab q) x hx (hs 0)

theorem path_leaf_volume {P : WP.PsiTheory} (G : WeilPeterssonGeometry.{u,v} P)
    (hs : ∀ c, WP.Stable 0 ((pathCut q).boundaryCount c))
    (x : Fin 2 → ℝ) (hx : ∀ i, 0 ≤ x i) (e : Fin 2) :
    wpVolume G 0 ((pathCut q).boundaryCount e.succ) ((pathCut q).boundaryLengths x e.succ) =
      ((2*Real.pi^2)^WP.dimension 0 (1+cuspCount (pathCut q) e.succ)*
        ((cuspCount (pathCut q) e.succ).factorial : ℝ))*
      boundaryCoefficient P G 0 1 (fun _ => x e) (cuspCount (pathCut q) e.succ) :=
  component_boundary_coefficient G (pathCut q) e.succ (leafLab q e) x hx (hs e.succ)

end WP.V5.SphereSimple
