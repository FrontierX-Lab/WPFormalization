import Papers.WP.Proof.Geometry.ActualSphereSimplePairs.Volumes
import Papers.WP.Proof.Critical.CutCuspLabels

/-! Whole physical sphere path product, including the original P-power,
all three cusp factorials, and actual stable-zero boundary coefficients. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped Classical BigOperators
universe u v
namespace WP.V5.SphereSimple
open WP.External WP.V5.Local.CutSlot WP.V5.Stage1.CutBoundary
open WP.V5.Stage1.BoundaryGraph WP.Critical
variable {n : ℕ} (q : Fin n → Fin 3)

def physicalDegree : Fin 3 → ℕ := Fin.cases 2 (fun _ => 1)
def physicalLengths (x : Fin 2 → ℝ) : ∀ c : Fin 3, Fin (physicalDegree c) → ℝ :=
  Fin.cases x (fun e _ => x e)

@[simp] theorem physicalDegree_zero : physicalDegree 0=2 := rfl
@[simp] theorem physicalDegree_succ (e : Fin 2) : physicalDegree e.succ=1 := rfl
@[simp] theorem physicalDegree_one : physicalDegree 1=1 := physicalDegree_succ 0
@[simp] theorem physicalDegree_two : physicalDegree 2=1 := physicalDegree_succ 1

theorem path_boundaryCount (c : Fin 3) :
    (pathCut q).boundaryCount c=physicalDegree c+cuspCount (pathCut q) c := by
  refine Fin.cases ?_ (fun e => ?_) c
  · have h := Fintype.card_congr (boundaryOrdering (pathCut q) 0 (middleLab q))
    simpa only [Fintype.card_fin,physicalDegree_zero] using h.symm
  · have h := Fintype.card_congr (boundaryOrdering (pathCut q) e.succ (leafLab q e))
    simpa only [Fintype.card_fin,physicalDegree_succ] using h.symm

theorem path_cusp_histogram (c : Fin 3) :
    cuspCount (pathCut q) c=cutCuspHistogram q c := by
  rw [cutCuspHistogram_eq_card]
  simp only [cuspCount,pathCut,Fintype.card_subtype]

theorem path_dimension_sum (hs : ∀ c, WP.Stable 0 ((pathCut q).boundaryCount c)) :
    (∑ c : Fin 3, WP.dimension 0 (physicalDegree c+cuspCount (pathCut q) c))=n-5 := by
  have h0 := hs 0
  have h1 := hs 1
  have h2 := hs 2
  rw [path_boundaryCount] at h0 h1 h2
  have hc := WP.V5.Stage1.CarrierCut.sum_cusps (pathCut q)
  change (∑ c : Fin 3, cuspCount (pathCut q) c)=n at hc
  simp only [Fin.sum_univ_three] at hc ⊢
  simp only [WP.Stable,Nat.mul_zero,zero_add,physicalDegree_zero,physicalDegree_one,physicalDegree_two] at h0 h1 h2
  simp only [physicalDegree_zero,physicalDegree_one,physicalDegree_two,WP.dimension] at ⊢
  omega

theorem path_component_coefficient {P : WP.PsiTheory}
    (G : WeilPeterssonGeometry.{u,v} P)
    (hs : ∀ c, WP.Stable 0 ((pathCut q).boundaryCount c))
    (x : Fin 2 → ℝ) (hx : ∀ e, 0 ≤ x e) (c : Fin 3) :
    wpVolume G 0 ((pathCut q).boundaryCount c) ((pathCut q).boundaryLengths x c) =
      ((2*Real.pi^2)^WP.dimension 0 (physicalDegree c+cuspCount (pathCut q) c)*
        ((cuspCount (pathCut q) c).factorial : ℝ))*
      boundaryCoefficient P G 0 (physicalDegree c) (physicalLengths x c) (cuspCount (pathCut q) c) := by
  refine Fin.cases (path_middle_volume q G hs x hx) (fun e => path_leaf_volume q G hs x hx e) c

theorem path_volumeProduct_coefficient {P : WP.PsiTheory}
    (G : WeilPeterssonGeometry.{u,v} P)
    (hs : ∀ c, WP.Stable 0 ((pathCut q).boundaryCount c))
    (x : Fin 2 → ℝ) (hx : ∀ e, 0 ≤ x e) :
    (pathCut q).volumeProduct G x = (2*Real.pi^2)^(n-5)*
      ∏ c : Fin 3, ((cutCuspHistogram q c).factorial : ℝ)*
        boundaryCoefficient P G 0 (physicalDegree c) (physicalLengths x c) (cutCuspHistogram q c) := by
  unfold MulticurveCutData.volumeProduct
  have hc (c : Fin 3) := path_component_coefficient q G hs x hx c
  simp_rw [hc]
  rw [Finset.prod_mul_distrib,Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum,
    path_dimension_sum q hs]
  simp_rw [path_cusp_histogram]
  rw [Finset.prod_mul_distrib]
  ring

end WP.V5.SphereSimple
