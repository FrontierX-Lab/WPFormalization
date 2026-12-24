import Papers.WP.Proof.Coefficients.V5SphereInherited.Shifted
import Papers.WP.Proof.Combinatorics.SphereCriticalRoots.Candidates

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
open scoped BigOperators Classical
universe u v
namespace WP.V5.SpherePhysical
open WP WP.External WP.Critical
open WP.V5.Stage1.BoundaryGraph WP.V5.Stage1.ActualBoundaryGraph
open WP.V5.Stage1.FixedGenusTails WP.V5.Local.SphereFamily

/-- The real critical cap value is the product of the SAME single-vertex
values on the CLOSED critical endpoint, with every original slot retained. -/
theorem actual_cap_critical_value_product (P:PsiTheory)(G:WeilPeterssonGeometry.{u,v} P)
 (b:ℕ)(p:Fin b→ℕ)(hp:∀i,1≤p i)(hp2:∀i,p i≤2)(L0:ℝ)(hL0:0≤L0)
 (L:∀i,Fin (p i)→ℝ)(hL:∀i j,L i j∈Set.Icc (0:ℝ) L0):
 capProductValue P G b p L xCritical=∏i,singleBoundaryValue P G 0 (p i) (L i) xCritical:=by
 have hs:HasSum (fun n:ℕ=>PowerSeries.coeff n (capProductSeries P G b p L)*xCritical^n)
  (∏i,singleBoundaryValue P G 0 (p i) (L i) xCritical):=by
  apply formal_product_hasSum Finset.univ _ _ xCritical Analysis.xCritical_pos_parameter.le
  · intro i _ n
    simpa only [boundarySeries,PowerSeries.coeff_mk] using
     (boundary_coefficient_sandwich P G 0 (p i) (hp i) (L i) (fun j=>(hL i j).1) n).1
  · intro i _
    simpa only [boundarySeries,PowerSeries.coeff_mk,singleBoundaryValue] using
     (planar_bounded_boundary_critical_summable P G (p i) (hp i) (hp2 i) L0 hL0 (L i) (hL i)).hasSum
 exact hs.tsum_eq

lemma boundary_series_one_slot (P:PsiTheory)(G:WeilPeterssonGeometry.{u,v} P)
 (p:ℕ)(hp:p=1)(L:Fin p→ℝ):
 boundarySeries P G 0 p L=boundarySeries P G 0 1 (fun _=>L ⟨0,by omega⟩):=by
 subst p
 have hL:L=(fun _=>L 0):=by funext i;exact congrArg L (Subsingleton.elim i 0)
 rw [hL]

lemma boundary_value_one_slot (P:PsiTheory)(G:WeilPeterssonGeometry.{u,v} P)
 (p:ℕ)(hp:p=1)(L:Fin p→ℝ)(x:ℝ):
 singleBoundaryValue P G 0 p L x=singleBoundaryValue P G 0 1 (fun _=>L ⟨0,by omega⟩) x:=by
 subst p
 have hL:L=(fun _=>L 0):=by funext i;exact congrArg L (Subsingleton.elim i 0)
 rw [hL]

lemma boundary_profile_one_slot (p:ℕ)(hp:p=1)(L:Fin p→ℝ):
 (∏i,boundaryFactor y₀ (L i))=boundaryFactor y₀ (L ⟨0,by omega⟩):=by
 subst p
 exact Fin.prod_univ_one _

end WP.V5.SpherePhysical
