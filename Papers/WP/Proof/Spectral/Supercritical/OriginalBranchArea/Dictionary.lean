import Papers.WP.Proof.Spectral.Supercritical.LogCuspBudget.BranchEuler
import Papers.WP.Proof.External.ShortActualCutRealizationGeometry

/-! Area of the genuine original cut pieces, with every original labelled
cusp and half-side. The SAME source cut is used throughout. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
universe u v w z
namespace WP.V5.Stage1.SourceBranchArea
open Set MeasureTheory WP.External WP.RandomGeometry
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open scoped ENNReal BigOperators
variable {P:WP.PsiTheory}{G:WeilPeterssonGeometry.{u,v} P}{H:HyperbolicCurveGeometry.{u,v,w} G}
    (A:AmbientRealization H)(T:MulticurveTopology.{u,v,w,z} G H)
    {g n k:ℕ}(o:T.Orbit g n k)(X:G.Moduli g n (fun _=>0))
    (kappa:Fin k→H.Primitive g n X)(ho:T.orbitMem o X kappa)
    (C:CutComponentRealization A T o X kappa ho)

/-- Full boundary count from the COMPLETE original cusp/half-side bijections,
including two distinct formal slots on the same physical ambient curve. -/
lemma original_boundaryCount_eq_model (a:Fin (T.cut o).components):
    (T.cut o).boundaryCount a=(C.piece a).model.cusps+(C.piece a).model.boundaries:=by
  have he:=Fintype.card_congr (Equiv.sumCongr (C.cuspEquiv a) (C.halfSideEquiv a))
  change Fintype.card ((T.cut o).Boundary a)=_
  simpa only [MulticurveCutData.Boundary,Fintype.card_sum,Fintype.card_fin] using he.symm

/-- The source original component factory already supplies the correct
geometric genus and every end label; actual full Gauss--Bonnet supplies area. -/
theorem actual_original_planar_branch_area (e:Fin k)(U:Finset (Fin (T.cut o).components))
    (hside:(T.cut o).IsSide e U)(hgen:(T.cut o).SideGenus U 0):
    (∑a∈U,(C.piece a).model.surface.area univ)=
      ENNReal.ofReal (2*Real.pi*((((T.cut o).cuspSet U).card:ℝ)-1)):=by
  have hchi (a:Fin (T.cut o).components):((C.piece a).model.negativeEuler:ℝ)=
      2*((T.cut o).genus a:ℝ)+((T.cut o).boundaryCount a:ℝ)-2:=by
    have hn:(C.piece a).model.negativeEuler+2=
        2*(T.cut o).genus a+(T.cut o).boundaryCount a:=by
      rw [original_boundaryCount_eq_model A T o X kappa ho C a,←C.genus_eq a]
      have h:=(C.piece a).model.euler_eq
      omega
    have hr:((C.piece a).model.negativeEuler:ℝ)+2=
        2*((T.cut o).genus a:ℝ)+((T.cut o).boundaryCount a:ℝ):=by exact_mod_cast hn
    linarith
  have he:(∑a∈U,((C.piece a).model.negativeEuler:ℝ))=(((T.cut o).cuspSet U).card:ℝ)-1:=by
    calc
      _=∑a∈U,(((2*(T.cut o).genus a+(T.cut o).boundaryCount a:ℕ):ℝ)-2):=by
        apply Finset.sum_congr rfl
        intro a _
        simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] using hchi a
      _=_:=LogCuspBudget.planar_side_euler_cost (T.cut o) e U hside hgen
  have hgb (a:Fin (T.cut o).components):
      (C.piece a).model.surface.area univ=ENNReal.ofReal (2*Real.pi*((C.piece a).model.negativeEuler:ℝ)):=
    (C.piece a).model.gauss_bonnet
  simp_rw [hgb]
  rw [←ENNReal.ofReal_sum_of_nonneg (fun a _=>by positivity),←Finset.mul_sum,he]

end WP.V5.Stage1.SourceBranchArea
