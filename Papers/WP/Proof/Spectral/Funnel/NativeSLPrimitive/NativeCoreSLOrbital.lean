import Papers.WP.Proof.Spectral.Funnel.NativeSLPrimitive.NativeCoreSLTrace

/-! The full primitive orbital functional is computed on literal SL classes.
Both orientations are represented by 1/sinh, exactly cancelling the source's
2 in the usual oriented 1/(2sinh) orbital kernel. No filling filter is inserted. -/
noncomputable section
set_option autoImplicit false
universe u v
namespace WP.V5.Spectral.NativeSLPrimitiveProof
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.BorderedSource
open WP.External.HyperbolicPacking WP.Geometry.HyperbolicModel
open PrimitiveAxisBridge Set Finset
open scoped UpperHalfPlane MatrixGroups

def repeatedOrbitalTerm (f : ℝ→ℝ) (T ell : ℝ) : ℝ :=
  ∑ nu ∈ Finset.Icc 1 ⌊T/ell⌋₊, ell*f ((nu:ℝ)*ell)/Real.sinh ((nu:ℝ)*ell/2)

def nativeFullOrbital {S : QuotientSurface.{u}} (A : PrimitiveGeometry.{u,v} S)
    (f : ℝ→ℝ) (T : ℝ) : ℝ :=
  ∑ a ∈ A.short T,repeatedOrbitalTerm f T (A.length a)

/-- Literal SL action and its EXISTING primitive-axis quotient. The cutoff
keeps all repetitions whose length is at most T. It is not an arbitrary
functional stipulated to agree with a native or expected-count result. -/
def actualSLFullOrbital (Delta : Subgroup SL(2,ℝ)) (f : ℝ→ℝ) (T : ℝ) : ℝ :=
  ∑' a : Classes.Primitive Delta, if Classes.length Delta a ≤ T then
    repeatedOrbitalTerm f T (Classes.length Delta a) else 0

/-- Exact full-orbital equality for every real test and every real cutoff.
This is a consequence of the complete actual primitive bijection; neither
an orbital equality nor a nonwaist filling predicate is a source premise. -/
theorem native_full_orbital_eq_SL {S : QuotientSurface.{u}} {Gamma Lambda : SurfaceGroup}
    (A : PrimitiveGeometry.{u,v} S) (CS : CoreCoordinateRealization S Gamma) (C : PSL2)
    (hC : Gamma.val.group.map (MulAut.conj C).toMonoidHom=Lambda.val.group)
    (l : SL2Lift Lambda.val.group) [IsCancelSMul l.group ℍ] (f : ℝ→ℝ) (T : ℝ) :
    nativeFullOrbital A f T=actualSLFullOrbital l.group f T := by
  classical
  let e := nativePrimitiveSLEquiv A CS C hC l
  unfold actualSLFullOrbital
  rw [←e.tsum_eq]
  have he (a : A.Primitive) : Classes.length l.group (e a)=A.length a :=
    nativePrimitiveSLEquiv_length A CS C hC l a
  simp_rw [he]
  rw [tsum_eq_sum (s:=A.short T)]
  · unfold nativeFullOrbital
    apply Finset.sum_congr rfl
    intro a ha
    exact (ite_eq_left (show A.length a ≤ T from (A.mem_short T a).mp ha)).symm
  · intro a ha
    exact ite_eq_right (fun h=>ha ((A.mem_short T a).mpr h))

end WP.V5.Spectral.NativeSLPrimitiveProof
