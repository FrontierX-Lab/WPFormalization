import Papers.WP.Proof.Local.ActualStarOrbitalValues.Empty

noncomputable section
set_option autoImplicit false
universe u v w
open Set
open scoped UpperHalfPlane MatrixGroups Classical
namespace WP.V5.CuspLargeOrbital
open WP.External WP.External.HyperbolicPacking WP.V5.Spectral

/-- The SAME actual ambient Gauss--Bonnet area exceeds the filling budget
under total complexity 2g+n, including every fixed genus and genus zero.
No area/count estimate is supplied as a Source field. -/
theorem ambient_area_large_cusp {P:WP.PsiTheory}{G:WeilPeterssonGeometry.{u,v} P}
 {H:HyperbolicCurveGeometry.{u,v,w} G}(A:AmbientRealization H)
 (g n:ℕ)(X:G.Moduli g n (fun _=>0))(T:ℝ)
 (hComplex:2*T/Real.pi+2<2*(g:ℝ)+(n:ℝ)):
 4*T<((A.model g n X).surface.area univ).toReal:=by
 let B:=A.model g n X
 have hgB:B.genus=g:=(A.topology g n X).1
 have hnB:B.cusps=n:=(A.topology g n X).2
 have hbB:B.boundaries=0:=A.cusped g n X
 have heNat:B.negativeEuler+2=2*g+n:=by
  simpa only [hgB,hnB,hbB,Nat.add_zero] using B.euler_eq
 have he:(B.negativeEuler:ℝ)+2=2*(g:ℝ)+(n:ℝ):=by exact_mod_cast heNat
 have hm:2*T/Real.pi<(B.negativeEuler:ℝ):=by linarith
 have hp:2*T<(B.negativeEuler:ℝ)*Real.pi:=(div_lt_iff₀ Real.pi_pos).mp hm
 rw [B.gauss_bonnet,ENNReal.toReal_ofReal (by positivity)]
 nlinarith

end WP.V5.CuspLargeOrbital
