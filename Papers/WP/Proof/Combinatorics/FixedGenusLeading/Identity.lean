import Papers.WP.Proof.Coefficients.V5FixedGenusCap.Source
import Papers.WP.Proof.Combinatorics.LeadingCompact.Source
import Papers.WP.Proof.Local.SphereFamilyEndpoint.Model

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
open scoped BigOperators Classical Topology
universe u v
namespace WP.V5.FixedLeading
open Set Filter WP WP.External WP.RandomGeometry WP.Critical
open WP.V5.Stage1.RootedGenus WP.V5.Stage1.SkeletonSeries WP.V5.Stage1.LeadingCandidates
open WP.V5.Stage1.LeadingCompact WP.V5.Stage1.BoundaryGraph WP.V5.Stage1.ActualBoundaryGraph
open WP.V5.Local.SphereFamily WP.V5.FixedGenusCap WP.Task2.CoefficientsWindows

/-- Exact SAME original leading candidate at every fixed positive genus.
The critical root-cap coefficient retains its actual Phi_g' parent;
no saddle parameter or large-genus approximation enters the identity. -/
theorem actual_candidate_fixed_genus_identity (P:PsiTheory)(G:WeilPeterssonGeometry.{u,v} P)
 {r q:ℕ}(S:CutSkeleton r q)(hS:S.Connected)(U:Finset (Fin q))
 (hc:U.card=1∨U.card=2)(h d:Fin q→ℕ)
 (hRoot:∀i∈U,Stable (h i) (S.degree i+d i))
 (hCover:∀e:Fin r,S.edgeVertex (e,0)∈U∨S.edgeVertex (e,1)∈U)
 (root:Fin q)(hr:root∈leadingCandidates S U h)
 (g n:ℕ)(hg:1≤g)(hn:2≤n)(ha:(∑i∈U,d i)≤n)
 (x:Fin r→ℝ)(hx:∀e,0≤x e):
 (rootCuspKernel P G S U d (parentGenus root g) n x/cuspVolume G g n)/(n:ℝ)^U.card=
 ((2*Real.pi^2)^(-(r:ℤ))/(∏i∈U,((d i).factorial:ℝ)))*rootVolumeProduct P G S U h d x*
  (PowerSeries.coeff (n-∑i∈U,d i)
   (capProductSeries P G (capVertices U root).card (capDegrees S U root)
     (capLengths S U root x)*boundarySeries P G g (S.degree root) (physicalLengths S x root))/
   realCoeff (iteratedDeriv 1 (Phi P g)) (n-1)/(n:ℝ)^(S.degree root-1)):=by
 have hU:U.Nonempty:=Finset.card_pos.mp (by omega)
 have hdeg:=candidate_root_degree S hS U hU h hCover root hr
 have hc1:1≤S.degree root:=by omega
 have hdata:=candidate_actual_euler S hS U hU h hCover root hr g hg
 have hrt:∀i∈U,Stable (parentGenus root g i) (S.degree i+d i):=by
  intro i hi
  rw [hdata.1 i hi]
  exact hRoot i hi
 have he:=WP.V5.Stage1.RootedSkeleton.actual_root_cusp_parent_ratio P G S (parentGenus root g) d U
  g n (by omega) (by unfold Stable;omega) hrt hdata.2 ha x hx
 have hv:(∏i∈U,wpVolume G (parentGenus root g i) (S.degree i+d i)
   (extendBoundaryLengths (S.degree i+d i) (physicalLengths S x i))/
    (2*Real.pi^2)^(dimension (parentGenus root g i) (S.degree i+d i)))=
    rootVolumeProduct P G S U h d x:=by
  apply Finset.prod_congr rfl
  intro i hi
  rw [hdata.1 i hi]
 rw [hv] at he
 change rootCuspKernel P G S U d (parentGenus root g) n x/cuspVolume G g n=_ at he
 have hcand:=candidate_series_cap_root P G S U root (candidate_outside S U h root hr) g x
 change (∏v∈Finset.univ\U,boundarySeries P G (parentGenus root g v) (S.degree v)
   (physicalLengths S x v))=_ at hcand
 rw [hcand] at he
 rw [he,←hdeg]
 have hnne:(n:ℝ)≠0:=by exact_mod_cast (show n≠0 by omega)
 have hp:(n:ℝ)^(S.degree root)=(n:ℝ)*(n:ℝ)^(S.degree root-1):=by
  rw [←pow_succ',Nat.sub_add_cancel hc1]
 rw [hp]
 field_simp [hnne]

end WP.V5.FixedLeading
