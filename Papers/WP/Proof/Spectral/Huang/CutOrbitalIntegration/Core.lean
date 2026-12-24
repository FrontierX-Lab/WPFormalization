import Papers.WP.Proof.Spectral.Huang.UnmarkedOrbital.Native
import Papers.WP.Proof.Spectral.Huang.CutOrbital.Source

/-! Real core coordinates identify AH on a genuine cut component with AH
on its same-group source point, without assuming peripheral matches or an
orbital formula. No cut-record count is hidden in this geometric lemma. -/
noncomputable section
set_option autoImplicit false
universe u v w
open Set
open scoped UpperHalfPlane MatrixGroups Classical
namespace WP.V5.CutOrbitalIntegration
open WP.External.HyperbolicPacking WP.V5.Spectral WP.V5.Local WP.V5.Local.Representation
open WP.V5.Local.BorderedSource WP.V5.Stage1.PrimitiveCarrier
open WP.V5.Spectral.NativeCoreConjugacyProof

/-- Literal physical AH is determined by the ACTUAL core group. The whole
frontier and induced primitive/FullFilling correspondence are proved by the
existing actual native isometry, not supplied as fields. -/
theorem core_orbital_eq {h a k h' a' k':ℕ} {x:Fin k→ℝ} {y:Fin k'→ℝ}
    (S:HuangBorderedSurface.{u,v} h a k x) (U:HuangBorderedSurface.{u,v} h' a' k' y)
    {Gamma Lambda:SurfaceGroup}
    (CS:CoreCoordinateRealization S.model.surface Gamma)
    (CU:CoreCoordinateRealization U.model.surface Lambda) (C:PSL2)
    (hC:Gamma.val.group.map (MulAut.conj C).toMonoidHom=Lambda.val.group)
    (f:ℝ→ℝ) (T:ℝ) : huangFillingOrbital S f T=huangFillingOrbital U f T :=
  UnmarkedOrbital.fillingOrbital_eq_boundary S U (nativeMarkedIsometry CS CU C hC)
    (UnmarkedOrbital.native_intrinsicBoundary CS CU C hC) f T

/-- Version on a literal actual bordered component, with its complete
boundary realization. The wrapper constructed in VALUE has model=B exactly;
no new surface, numeric proxy, orbital equality or primitive map is supplied. -/
theorem literal_core_orbital_value
    {P:WP.PsiTheory} {G:WP.External.WeilPeterssonGeometry.{u,v} P}
    {H:WP.External.HyperbolicCurveGeometry.{u,v,w} G}
    {A:AmbientRealization H} {hc:WP.V5.Local.Joint.CompleteAmbient A}
    {B0:WP.V5.Local.Joint.SourceBundle A hc} (W0:WP.V5.Local.WPSource.ClassicalWPSource B0)
    (Slices:ClassicalBorderedSlices W0) (M:HuangBorderedModuliFamily.{u,v,w} G)
    (N:NativeBorderedFamilySource Slices M)
    (B:BorderedGeometry.{u,w}) (R:WP.External.ShortFillingGeometry.BoundaryRealization B)
    {Gamma:SurfaceGroup} (CS:CoreCoordinateRealization B.surface Gamma)
    (p:WP.V5.OrbitalPartition.MarkedCarrierPoint W0) (C:PSL2)
    (hC:Gamma.val.group.map (MulAut.conj C).toMonoidHom=
      (WP.V5.Local.BorderedWP.markedImage p.representation).val.group)
    (f:ℝ→ℝ) (T:ℝ) :
    (∑gamma∈(B.curves.short T).filter (WP.External.ShortFullFillingGeometry.FullFilling B R),
      ∑nu∈Finset.Icc 1 ⌊T/B.curves.length gamma⌋₊,
        B.curves.length gamma*f (nu*B.curves.length gamma)/Real.sinh (nu*B.curves.length gamma/2))=
      huangFillingOrbital (p.surface Slices M) f T := by
  let x:Fin B.boundaries→ℝ:=fun i=>B.curves.length (R.curve i)
  let S:HuangBorderedSurface.{u,w} B.genus B.cusps B.boundaries x:=
    ⟨B,R,rfl,rfl,Equiv.refl _,by intro i;rfl⟩
  change huangFillingOrbital S f T=_
  exact core_orbital_eq S (p.surface Slices M) CS
    (N.core p.genus p.cusps p.slots p.stable p.lengths p.positive p.representation) C hC f T

end WP.V5.CutOrbitalIntegration
