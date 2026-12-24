import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.CuspFirst
import Papers.WP.Proof.RandomGeometry.CutVolumeTransport
import Papers.WP.Proof.Combinatorics.CutBoundary.Volume

/-! Genuine source-pattern covariance of the SAME actual cut kernel.
All physical lengths, original cusp labels and loop halfsides are retained. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups Classical ENNReal BigOperators
namespace WP.V5.RecoveredSigned
open WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.V5.Local.BorderedWP WP.V5.Local.BorderedSource WP.V5.Local.TupleIntegral
open WP.V5.RawFibre WP.V5.Local.CutSlot
open WP.V5.Stage1.CutBoundary WP.V5.BoundaryRelabelProposal.Actual WP.Critical
/-- Complete products over ALL OTHER components transport by a true vertex
bijection. No division by a possibly zero child volume is used. -/
theorem prod_other_equiv {alpha beta:Type*}[Fintype alpha][Fintype beta]
    [DecidableEq alpha][DecidableEq beta](e:alpha≃beta)(c:alpha)(f:beta→ℝ) :
    (∏i∈Finset.univ.erase c,f (e i))=∏i∈Finset.univ.erase (e c),f i := by
  have hm:(Finset.univ.erase c).map e.toEmbedding=Finset.univ.erase (e c):=by
    ext i
    simp only [Finset.mem_map,Finset.mem_erase,Finset.mem_univ,and_true]
    constructor
    · rintro ⟨a,ha,rfl⟩
      exact e.injective.ne ha
    · intro hi
      exact ⟨e.symm i,fun h=>hi (by simpa using congrArg e h),e.apply_symm_apply i⟩
  rw [←hm,Finset.prod_map]
  rfl

/-- Literal actual root WP integral times the unnormalized WP volumes of
ALL OTHER components. It is a finite source kernel, not a model field. -/
def actualChildSignedFactor {P:PsiTheory}{G:WeilPeterssonGeometry.{u,v} P}
    (F:FibreFamily G){n r:ℕ}(D:MulticurveCutData n r)
    (st:∀v,WP.Stable (D.genus v) (D.boundaryCount v))(c:Fin D.components)
    (x:Fin r→ℝ)(hx:∀e,0≤x e)(R:ℝ)(hR:0≤R)(j:ℕ)(hj:0<j)(f:BorelWindowTest R j) : ℝ :=
  (∫Y,F (D.genus c) (D.boundaryCount c) (st c) (D.boundaryLengths x c)
    (actual_boundary_lengths_nonneg D c x hx) R hR j hj f Y
      ∂G.wpMeasure (D.genus c) (D.boundaryCount c) (D.boundaryLengths x c))*
    ∏v∈Finset.univ.erase c,wpVolume G (D.genus v) (D.boundaryCount v) (D.boundaryLengths x v)


variable {P:PsiTheory}{G:WeilPeterssonGeometry.{u,v} P}
  {H:HyperbolicCurveGeometry.{u,v,w} G}{A:AmbientRealization H}{hc:CompleteAmbient A}
  {SB:SourceBundle A hc}(W0:ClassicalWPSource SB)(S:ClassicalBorderedSlices W0)
  (F:FibreFamily G)
  (hF:∀(g n:ℕ)(st:WP.Stable g n)(L:Fin n→ℝ)(hL:∀i,0≤L i)
    (R:ℝ)(hR:0≤R)(j:ℕ)(hj:0<j)(f:BorelWindowTest R j)
    (rho:MarkedRepresentation (W0.typeData g n st).referencePeripheral L),
    F g n st L hL R hR j hj f
      ((S.typeSource g n st).toOriginal L hL (toModuli rho))=
      WP.V5.ActualSignedFibre.signedFibre
        (WP.V5.ActualCutFibres.representedCoreGroup
          (W0.typeData g n st).referencePeripheral L rho) R j (extendWindowTest f.val))

variable {n r:ℕ}{D E:MulticurveCutData n r}(I:D.Isomorphism E)
  (st:∀c,WP.Stable (D.genus c) (D.boundaryCount c))

include hF in
/-- Genuine full WP signed-fibre covariance for each component of ANY full
labelled cut isomorphism. Every loop side and every original cusp survives. -/
theorem isomorphism_component_signed_integral (c:Fin D.components)
    (x:Fin r→ℝ)(hx:∀e,0≤x e)(R:ℝ)(hR:0≤R)(j:ℕ)(hj:0<j)(f:BorelWindowTest R j) :
    (∫Y,F (D.genus c) (D.boundaryCount c) (st c) (D.boundaryLengths x c)
      (actual_boundary_lengths_nonneg D c x hx) R hR j hj f Y
        ∂G.wpMeasure (D.genus c) (D.boundaryCount c) (D.boundaryLengths x c))=
      ∫Y,F (E.genus (I.vertexEquiv c)) (E.boundaryCount (I.vertexEquiv c))
        (I.stable st (I.vertexEquiv c)) (E.boundaryLengths x (I.vertexEquiv c))
        (actual_boundary_lengths_nonneg E (I.vertexEquiv c) x hx) R hR j hj f Y
          ∂G.wpMeasure (E.genus (I.vertexEquiv c)) (E.boundaryCount (I.vertexEquiv c))
            (E.boundaryLengths x (I.vertexEquiv c)) := by
  have hs:WP.Stable (D.genus c) (E.boundaryCount (I.vertexEquiv c)):=by
    simpa only [I.genus_eq c] using I.stable st (I.vertexEquiv c)
  have he:=actual_WP_integral_reindex W0 S F hF (D.genus c)
    (E.boundaryCount (I.vertexEquiv c)) (D.boundaryCount c) hs (st c)
    (E.boundaryLengths x (I.vertexEquiv c))
    (actual_boundary_lengths_nonneg E (I.vertexEquiv c) x hx)
    (D.boundaryLengths x c) (actual_boundary_lengths_nonneg D c x hx)
    (I.boundaryIndexEquiv c) (I.boundaryLengths_reindex x c) R hR j hj f
  have hg:(⟨D.genus c,hs⟩:{g:ℕ //WP.Stable g (E.boundaryCount (I.vertexEquiv c))})=
      ⟨E.genus (I.vertexEquiv c),I.stable st (I.vertexEquiv c)⟩:=
    Subtype.ext (I.genus_eq c).symm
  have hIntegral:=congrArg (fun a:{g:ℕ //WP.Stable g (E.boundaryCount (I.vertexEquiv c))}=>
    ∫Y,F a.val (E.boundaryCount (I.vertexEquiv c)) a.property
      (E.boundaryLengths x (I.vertexEquiv c))
      (actual_boundary_lengths_nonneg E (I.vertexEquiv c) x hx) R hR j hj f Y
        ∂G.wpMeasure a.val (E.boundaryCount (I.vertexEquiv c))
          (E.boundaryLengths x (I.vertexEquiv c))) hg
  exact he.symm.trans hIntegral

include hF in
/-- Full actual root-I_f times ALL OTHER full-G child volumes is invariant
under a complete labelled cut isomorphism. No volume division is used. -/
theorem isomorphism_actual_signed_factor (c:Fin D.components)
    (x:Fin r→ℝ)(hx:∀e,0≤x e)(R:ℝ)(hR:0≤R)(j:ℕ)(hj:0<j)(f:BorelWindowTest R j) :
    actualChildSignedFactor F D st c x hx R hR j hj f=
      actualChildSignedFactor F E (I.stable st) (I.vertexEquiv c) x hx R hR j hj f := by
  have hv:(∏v∈Finset.univ.erase c,wpVolume G (D.genus v) (D.boundaryCount v) (D.boundaryLengths x v))=
      ∏v∈Finset.univ.erase (I.vertexEquiv c),wpVolume G (E.genus v) (E.boundaryCount v)
        (E.boundaryLengths x v):=by
    calc
      _=∏v∈Finset.univ.erase c,wpVolume G (E.genus (I.vertexEquiv v))
        (E.boundaryCount (I.vertexEquiv v)) (E.boundaryLengths x (I.vertexEquiv v)):=by
          apply Finset.prod_congr rfl
          intro v _hv
          exact I.wpVolume_eq G x hx st v
      _=_:=prod_other_equiv I.vertexEquiv c (fun v=>wpVolume G (E.genus v) (E.boundaryCount v) (E.boundaryLengths x v))
  unfold actualChildSignedFactor
  rw [isomorphism_component_signed_integral W0 S F hF I st c x hx R hR j hj f,hv]

end WP.V5.RecoveredSigned
