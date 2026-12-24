import Papers.WP.Proof.Coefficients.V5FixedGenusClassified.Parent
import Papers.WP.Proof.Coefficients.V5ActualBoundaryGraph.CapDegrees

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5000000
universe u v
open Filter Set
open scoped Topology BigOperators
namespace WP.V5.FixedGenusClassified
open WP WP.External WP.V5.Stage1.BoundaryGraph WP.V5.Stage1.ActualBoundaryGraph

/-- Actual complete classified numerator, including EVERY stable genus
allocation, divided by the actual fixed-genus parent and labelled n/n^c. -/
theorem actual_classified_parent_bound (P:PsiTheory)
 (G:WeilPeterssonGeometry.{u,v} P)(g a c:ℕ)(hc:1≤c)(b w N:ℕ)(hw:0<w)
 (q:Fin b→ℕ)(p:Fin w→ℕ)(hq:∀i,1≤q i)(hq2:∀i,q i≤2)(hp:∀i,1≤p i)
 (L0:ℝ)(hL0:0≤L0):
 ∃K:ℝ,0<K ∧∀ᶠn:ℕ in atTop,∀(Lc:∀i,Fin (q i)→ℝ)(Ls:∀i,Fin (p i)→ℝ),
  (∀i j,Lc i j∈Icc (0:ℝ) L0)→(∀i j,Ls i j∈Icc (0:ℝ) L0)→
  0≤((n:ℝ)*PowerSeries.coeff (n-a) (classifiedGraphSeries P G b w N q p Lc Ls)/
    realCoeff (iteratedDeriv 1 (Phi P g)) (n-1))/(n:ℝ)^c ∧
  ((n:ℝ)*PowerSeries.coeff (n-a) (classifiedGraphSeries P G b w N q p Lc Ls)/
    realCoeff (iteratedDeriv 1 (Phi P g)) (n-1))/(n:ℝ)^c≤
    K*Real.rpow ((n:ℝ)+1) ((5*(N:ℝ)-5*w)/2+(∑i:Fin w,(p i:ℝ))-(5*(g:ℝ)-5)/2-c):=by
 obtain ⟨D,hD,hBound⟩:=actual_classified_critical_bound P G b w N hw q p hq hq2 hp L0 hL0
 let S:Set ((∀i,Fin (q i)→ℝ)×(∀i,Fin (p i)→ℝ)):=
  {x|(∀i j,x.1 i j∈Icc (0:ℝ) L0) ∧ (∀i j,x.2 i j∈Icc (0:ℝ) L0)}
 let F:=fun x:(∀i,Fin (q i)→ℝ)×(∀i,Fin (p i)→ℝ)=>
  classifiedGraphSeries P G b w N q p x.1 x.2
 let gamma:ℝ:=(5*(N:ℝ)-5*w)/2+(∑i:Fin w,(p i:ℝ))-1
 obtain ⟨K,hK,hParent⟩:=critical_power_actual_parent_bound P G g a c hc S F gamma D hD
  (fun x hx n=>hBound x.1 x.2 hx.1 hx.2 n)
 refine ⟨K,hK,?_⟩
 filter_upwards [hParent] with n hn
 intro Lc Ls hLc hLs
 have h:=hn (Lc,Ls) ⟨hLc,hLs⟩
 have he:gamma-(5*(g:ℝ)-5)/2-(c-1:ℕ)=
   (5*(N:ℝ)-5*w)/2+(∑i:Fin w,(p i:ℝ))-(5*(g:ℝ)-5)/2-c:=by
  dsimp [gamma]
  rw [Nat.cast_sub hc]
  norm_num
  ring
 simpa only [F,he] using h

lemma fixed_genus_carrier_power_identity (g N h0 k sigma u0 v0 w c:ℕ)(p:Fin w→ℕ)
 (hEuler:(N:ℤ)+h0+k-sigma+1=(g:ℤ)+u0+v0+w+c)
 (hSlots:(∑i,p i)+u0+2*v0+2*sigma=k):
 (5*(N:ℝ)-5*w)/2+(∑i:Fin w,(p i:ℝ))-(5*(g:ℝ)-5)/2-c=
  -(5*(h0:ℝ)+3*((k:ℝ)-u0-c)-sigma-v0)/2:=by
 have hE:(N:ℝ)+h0+k-sigma+1=(g:ℝ)+u0+v0+w+c:=by exact_mod_cast hEuler
 have hS:(∑i:Fin w,(p i:ℝ))+u0+2*v0+2*sigma=(k:ℝ):=by exact_mod_cast hSlots
 linarith

/-- The source fixed-genus n^(-B) coefficient bound with its EXACT B.
Euler and physical slot identities are normal graph premises. No
large-genus threshold or positive-density saddle is used. -/
theorem actual_fixed_genus_carrier_power_bound (P:PsiTheory)
 (G:WeilPeterssonGeometry.{u,v} P)(g N h0 k sigma u0 v0 w a c:ℕ)
 (hc:c=1∨c=2)(hw:0<w)(p:Fin w→ℕ)(hp:∀i,1≤p i)
 (hEuler:(N:ℤ)+h0+k-sigma+1=(g:ℤ)+u0+v0+w+c)
 (hSlots:(∑i,p i)+u0+2*v0+2*sigma=k)(L0:ℝ)(hL0:0≤L0):
 ∃K:ℝ,0<K ∧∀ᶠn:ℕ in atTop,
  ∀(Lc:∀i,Fin (capDegrees u0 v0 i)→ℝ)(Ls:∀i,Fin (p i)→ℝ),
  (∀i j,Lc i j∈Icc (0:ℝ) L0)→(∀i j,Ls i j∈Icc (0:ℝ) L0)→
  0≤((n:ℝ)*PowerSeries.coeff (n-a)
    (classifiedGraphSeries P G (u0+v0) w N (capDegrees u0 v0) p Lc Ls)/
     realCoeff (iteratedDeriv 1 (Phi P g)) (n-1))/(n:ℝ)^c ∧
  ((n:ℝ)*PowerSeries.coeff (n-a)
    (classifiedGraphSeries P G (u0+v0) w N (capDegrees u0 v0) p Lc Ls)/
     realCoeff (iteratedDeriv 1 (Phi P g)) (n-1))/(n:ℝ)^c≤
   K*Real.rpow ((n:ℝ)+1) (-(5*(h0:ℝ)+3*((k:ℝ)-u0-c)-sigma-v0)/2):=by
 have hc1:1≤c:=by rcases hc with rfl|rfl <;> omega
 have h:=actual_classified_parent_bound P G g a c hc1 (u0+v0) w N hw (capDegrees u0 v0) p
  (capDegrees_positive u0 v0) (capDegrees_le_two u0 v0) hp L0 hL0
 simpa only [fixed_genus_carrier_power_identity g N h0 k sigma u0 v0 w c p hEuler hSlots] using h

end WP.V5.FixedGenusClassified
