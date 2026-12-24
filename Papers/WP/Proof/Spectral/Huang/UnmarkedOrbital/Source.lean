import Papers.WP.Proof.Spectral.Huang.UnmarkedOrbital.Native
import Papers.WP.Proof.Spectral.Huang.OrbitalPartition.Definitions

/-! Literal same-source AH invariance under group conjugacy alone. No
positive-slot correspondence, Borel selector, or orbital identity is supplied. -/
noncomputable section
set_option autoImplicit false
universe u v w
namespace WP.V5.UnmarkedOrbital
open Set MeasureTheory WP.External WP.External.HyperbolicPacking WP.External.PantsCluster
open WP.External.ShortFillingGeometry WP.V5.Spectral
open WP.V5.Spectral.NativeCoreConjugacyProof WP.V5.Stage1.PrimitiveCarrier
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.V5.Local.BorderedSource WP.V5.Local.BorderedWP WP.V5.OrbitalPartition
open scoped UpperHalfPlane MatrixGroups

/-- ONE genuine measured isometry and a WHOLE boundary-trace bijection are
produced before ALL test functions/cutoffs. All physical repetitions remain
literal. Only the two actual marked-image groups are assumed conjugate. -/
theorem actual_group_orbital_invariant
    {Ppsi:WP.PsiTheory} {G:WeilPeterssonGeometry.{u,v} Ppsi}
    {H:HyperbolicCurveGeometry.{u,v,w} G} {A:AmbientRealization H}
    {hcA:CompleteAmbient A} {B0:SourceBundle A hcA} (W0:ClassicalWPSource B0)
    (Slices:ClassicalBorderedSlices W0) (M:HuangBorderedModuliFamily.{u,v,w} G)
    (N:NativeBorderedFamilySource Slices M) (p q:MarkedCarrierPoint W0)
    (C:PSL2)
    (hC:(markedImage p.representation).val.group.map (MulAut.conj C).toMonoidHom=
      (markedImage q.representation).val.group) :
    let S:=p.surface Slices M
    let U:=q.surface Slices M
    ∃e:PantsIsometry S.model U.model,
      MeasurePreserving e.point S.model.surface.area U.model.surface.area ∧
      (e.point '' intrinsicBoundary S.model=intrinsicBoundary U.model) ∧
      (∃s:Fin S.model.boundaries≃Fin U.model.boundaries,
        ∀i,e.point '' S.model.curves.trace (S.boundary.curve i)=
          U.model.curves.trace (U.boundary.curve (s i))) ∧
      ∀(f:ℝ→ℝ)(T:ℝ),huangFillingOrbital S f T=huangFillingOrbital U f T := by
  let S:=p.surface Slices M
  let U:=q.surface Slices M
  let CS:=N.core p.genus p.cusps p.slots p.stable p.lengths p.positive p.representation
  let CU:=N.core q.genus q.cusps q.slots q.stable q.lengths q.positive q.representation
  let e:=nativeMarkedIsometry CS CU C hC
  have hb:e.point '' intrinsicBoundary S.model=intrinsicBoundary U.model:=
    native_intrinsicBoundary CS CU C hC
  exact ⟨e,nativePoint_measurePreserving CS CU C hC,hb,
    boundary_trace_equiv S.boundary U.boundary e.point.toHomeomorph hb,
    fun f T=>fillingOrbital_eq_boundary S U e hb f T⟩

end WP.V5.UnmarkedOrbital
