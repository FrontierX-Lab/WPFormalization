import Papers.WP.Proof.Spectral.PositiveNonsimpleFunctional.Fibre
import Papers.WP.Proof.Spectral.Huang.OrbitalWPTransport.Geometry
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.Physical
import Papers.WP.Proof.Combinatorics.CutBoundary.Volume

/-! Actual AH root-slot covariance. The genuine earlier Geometry producer
and registered SAME-G stable boundary WP map are reused directly. No old
producer is cloned or recompiled; no tuple identity is used for AH. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w
open Set MeasureTheory
open scoped Classical UpperHalfPlane MatrixGroups
namespace WP.V5.OrbitalPair
open WP.External WP.External.HyperbolicPacking WP.V5.Spectral
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.V5.Local.BorderedWP WP.V5.Local.BorderedSource
open WP.V5.BoundaryRelabelProposal.Actual WP.V5.OrbitalWPTransport
variable {P:WP.PsiTheory}{G:WeilPeterssonGeometry.{u,v} P}
 {H:HyperbolicCurveGeometry.{u,v,w} G}{A:AmbientRealization H}{hc:CompleteAmbient A}
 {SB:SourceBundle A hc}(W0:ClassicalWPSource SB)(Slices:ClassicalBorderedSlices W0)
 (M:HuangBorderedModuliFamily.{u,v,w} G)(N:NativeBorderedFamilySource Slices M)

include W0 Slices N in
/-- Cusp labels stay fixed and every physical slot is transported by its
TRUE permutation. Actual WP measure and marked-group geometry prove this;
it is not definitional equality of two chosen moduli realizations. -/
theorem actual_average_physical_permutation (h a k:ℕ)(st:WP.Stable h (a+k))
 (x:Fin k→ℝ)(hx:∀i,0<x i)(sigma:Equiv.Perm (Fin k))(f:ℝ→ℝ)(T:ℝ):
 huangCarrierFibre G M h a k st x f T=
  huangCarrierFibre G M h a k st (x∘sigma) f T:=by
 let y:=x∘sigma
 have hy:∀i,0<y i:=fun i=>hx (sigma i)
 let perm:=physicalBoundaryPerm a sigma
 have hface:carrierBoundaryLengths a x∘perm=carrierBoundaryLengths a y:=
  carrierBoundaryLengths_physical_perm a x sigma
 have hex:=WP.V5.BoundaryRelabelProposal.Classical.stable_boundary_relabel W0 Slices h (a+k) st
  (carrierBoundaryLengths a x) (carrier_lengths_nonnegative a x hx) perm
 let geom(V:{L:Fin (a+k)→ℝ //∀i,0≤L i}):Prop:=
  ∃e:G.Moduli h (a+k) (carrierBoundaryLengths a x)≃ᵐG.Moduli h (a+k) V.val,
   MeasurePreserving e (G.wpMeasure h (a+k) (carrierBoundaryLengths a x)) (G.wpMeasure h (a+k) V.val) ∧
   ∀(rho:MarkedRepresentation (W0.typeData h (a+k) st).referencePeripheral (carrierBoundaryLengths a x))
    (tau:MarkedRepresentation (W0.typeData h (a+k) st).referencePeripheral V.val),
    e ((Slices.typeSource h (a+k) st).toOriginal _ (carrier_lengths_nonnegative a x hx) (toModuli rho))=
     (Slices.typeSource h (a+k) st).toOriginal V.val V.property (toModuli tau)→
    ∃C:PSL2,(markedImage rho).val.group.map (MulAut.conj C).toMonoidHom=(markedImage tau).val.group
 have hg:geom ⟨carrierBoundaryLengths a x∘perm,fun i=>carrier_lengths_nonnegative a x hx (perm i)⟩:=hex
 have hvec:(⟨carrierBoundaryLengths a x∘perm,fun i=>carrier_lengths_nonnegative a x hx (perm i)⟩:
    {L:Fin (a+k)→ℝ //∀i,0≤L i})=
   ⟨carrierBoundaryLengths a y,carrier_lengths_nonnegative a y hy⟩:=Subtype.ext hface
 rw [hvec] at hg
 obtain ⟨e,hMP,hGeom⟩:=hg
 exact (filling_fibre_of_geometric_map W0 Slices M N h a k st x y hx hy e hMP hGeom f T).2.2.2


include W0 Slices N in
/-- The SAME actual normalized planar I_H is symmetric in the positive
physical slots, with cusps fixed, full WP mass and P exponent retained. -/
theorem actual_normalized_fibre_physical_permutation (a k:ℕ)(st:WP.Stable 0 (a+k))
 (x:Fin k→ℝ)(hx:∀i,0<x i)(sigma:Equiv.Perm (Fin k))(f:ℝ→ℝ)(T:ℝ):
 WP.V5.Stage1.NonsimpleFunctional.normalizedFibre M a k st x f T=
  WP.V5.Stage1.NonsimpleFunctional.normalizedFibre M a k st (x∘sigma) f T:=by
 have hV:WP.External.wpVolume G 0 (a+k) (carrierBoundaryLengths a x)=
  WP.External.wpVolume G 0 (a+k) (carrierBoundaryLengths a (x∘sigma)):=by
  have he:=WP.V5.Stage1.CutBoundary.actual_wp_volume_reindex P G 0 (a+k) (a+k)
   (carrierBoundaryLengths a x) (physicalBoundaryPerm a sigma) st
   (carrier_lengths_nonnegative a x hx)
  rw [carrierBoundaryLengths_physical_perm] at he
  exact he.symm
 unfold WP.V5.Stage1.NonsimpleFunctional.normalizedFibre
 rw [WP.V5.Stage1.NonsimpleFunctional.rawFibre_eq_volume_mul_average,
  WP.V5.Stage1.NonsimpleFunctional.rawFibre_eq_volume_mul_average,hV,
  actual_average_physical_permutation W0 Slices M N 0 a k st x hx sigma f T]

/-- Positivity is proved for the actual I_H, and is only used under the
nonnegative test hypothesis in the weighted leading upper bound. -/
theorem actual_normalized_fibre_nonneg (a k:ℕ)(st:WP.Stable 0 (a+k))
 (x:Fin k→ℝ)(f:ℝ→ℝ)(T:ℝ)(hf:∀t,0≤f t):
 0≤WP.V5.Stage1.NonsimpleFunctional.normalizedFibre M a k st x f T:=by
 unfold WP.V5.Stage1.NonsimpleFunctional.normalizedFibre
 apply mul_nonneg (by positivity)
 unfold WP.V5.Stage1.NonsimpleFunctional.rawFibre
 split_ifs with hx
 · apply integral_nonneg
   intro X
   unfold huangFillingOrbital
   apply Finset.sum_nonneg
   intro gamma _
   apply Finset.sum_nonneg
   intro nu _
   have hl:0≤(M.realize 0 a k st x hx X).model.curves.length gamma:=
    (M.realize 0 a k st x hx X).model.curves.representative gamma |>.period_pos.le
   exact div_nonneg (mul_nonneg hl (hf _))
    (Real.sinh_nonneg_iff.mpr (div_nonneg (mul_nonneg (Nat.cast_nonneg nu) hl) (by norm_num)))
 · exact le_refl 0

end WP.V5.OrbitalPair
