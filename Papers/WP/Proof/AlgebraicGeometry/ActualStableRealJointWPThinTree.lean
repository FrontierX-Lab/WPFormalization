import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPThinIterate

/-! Repeated FN changes of variables give the genuine box integral. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open WP.External.TopPairing (insertionCoeff)

namespace Sparse

variable (P : PsiTheory)

open WP.External Cutting WP.V5.GenuineChildCut WP.Analysis.DifferentialPolynomials
open Filter MeasureTheory Set
open scoped _root_.Topology

variable {g n : ℕ}
local notation "V" => WP.boundaryVolumeModel topologicalPsiTheory
open Leading Leading.Fixed Leading.Fixed.Trinion WP.V5.BoundaryRelabelProposal
open WP.V5.Local WP.V5.Local.FN
open scoped ENNReal

namespace Sweep

theorem tree_volume (hg : 3 ≤ g) (hn : 0 < n) (q : List (Fin n × ℝ)) (hq : radii q)
    (L : Fin n → ℝ) (hL : ∀ i, 0 ≤ L i) :
    tree hg q L hL = boxIntegral ((V) g n) q L := by
  induction q generalizing L with
  | nil => exact Numerical.volume _ hn (show Stable g n by unfold Stable; omega) _ hL
  | cons a q ih =>
    obtain ⟨i,r⟩ := a
    have hr : 0 < r := hq _ (.head _)
    have hp := ih (fun z hz => hq _ (.tail _ hz))
    let f (x : ℝ) := boxIntegral ((V) g n) q (Function.update L i x)
    have hf : Continuous f := (box_cont (by unfold boundaryVolumeModel; fun_prop) q).comp
      ((cont_update i).comp (continuous_const.prodMk continuous_id))
    have he (x : ℝ) (hx : 0 ≤ x) :
        tree hg q _ (update_nonneg hL i hx) = f x :=
      hp _ (update_nonneg hL i hx)
    let T := rest L i q.length
    have ht := rest_nonneg hL i q.length
    have hb : relativeMass g T r
        (fun x => if hx : 0 ≤ x then tree hg q _ (update_nonneg hL i hx) else 0) =
        relativeMass g T r f := by
      funext x
      by_cases hx : x ∈ Ioo 0 r
      · simp only [relativeMass,indicator_of_mem hx,dite_eq_left hx.1.le,he x hx.1.le]
      simp [relativeMass,hx]
    rw [tree,boxIntegral]
    rw [hb]
    refine one_orbit hg T ht hr f hf ?_
    intro x hx
    rw [← he x hx.1.le]
    exact tree_nonneg _ _ _ _

theorem tree_actual (hg : 3 ≤ g) (hn : 0 < n) (q : List (Fin n × ℝ)) (hq : radii q)
    (L : Fin n → ℝ) (hL : ∀ i, 0 ≤ L i) :
    tree hg q L hL = boxIntegral (labelMass g n) q L :=
  (tree_volume hg hn q hq L hL).trans (box_actual hg hn q hq L hL).symm

end Sweep

end Sparse

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
