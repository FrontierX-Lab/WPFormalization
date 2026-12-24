import Papers.WP.Proof.Local.OriginalExteriorCoefficientReindex.Allocation
import Papers.WP.Proof.Marked.ExternalBoundaryPermutation
import Papers.WP.Proof.Coefficients.V5BoundaryGraphCoefficient.Definitions

/-! SAME G outside WP volume, from the source cusp-first vectors to the
actual boundary Taylor coefficient vectors. Only the already proved finite
WP polynomial permutation is used; no arbitrary moduli permutation map
or shape/integration identification is asserted. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
open scoped Classical BigOperators
universe u v
namespace WP.V5.ExteriorSeries
open WP.External WP.Task2.CoefficientsWindows WP.V5.Spectral

theorem extend_eq_append {q:ℕ}(m:ℕ)(L:Fin q→ℝ):
 extendBoundaryLengths (q+m) L=Fin.append L (fun _:Fin m=>0):=by
 funext i
 refine Fin.addCases (fun j=>?_) (fun j=>?_) i
 · simp only [extendBoundaryLengths,Fin.val_castAdd,dite_eq_left j.isLt,Fin.append_left]
 · have hn:¬q+j.val<q:=by omega
   simp only [extendBoundaryLengths,Fin.val_natAdd,dite_eq_right hn,Fin.append_right]

/-- Stable outside components keep their physical lengths; only the
zero-prefix/zero-suffix ordering changes, with the complete actual WP mass. -/
theorem cuspFirst_volume (P:PsiTheory)(G:WeilPeterssonGeometry.{u,v} P)
 (h m q:ℕ)(L:Fin q→ℝ)(hL:∀i,0≤L i)(hs:Stable h (m+q)):
 wpVolume G h (m+q) (carrierBoundaryLengths m L)=
   wpVolume G h (q+m) (extendBoundaryLengths (q+m) L):=by
 have ht:Stable h (q+m):=by simpa only [Nat.add_comm] using hs
 have hp:∀i:Fin (m+q),0≤carrierBoundaryLengths m L i:=by
   intro i
   refine Fin.addCases (fun j=>?_) (fun j=>?_) i
   · simp only [carrierBoundaryLengths,Fin.append_left,le_refl]
   · simpa only [carrierBoundaryLengths,Fin.append_right] using hL j
 have hq:∀i:Fin (q+m),0≤extendBoundaryLengths (q+m) L i:=by
   rw [extend_eq_append]
   intro i
   refine Fin.addCases (fun j=>?_) (fun j=>?_) i
   · simpa only [Fin.append_left] using hL j
   · simp only [Fin.append_right,le_refl]
 rw [WP.Geometry.wpVolume_eq_boundaryVolumeModel P G h (m+q) _ hs hp,
   WP.Geometry.wpVolume_eq_boundaryVolumeModel P G h (q+m) _ ht hq,
   carrierBoundaryLengths,extend_eq_append]
 exact boundaryVolumeModel_zero_prefix_eq_suffix P h m q L

end WP.V5.ExteriorSeries
