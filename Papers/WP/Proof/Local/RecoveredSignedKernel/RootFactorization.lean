import Papers.WP.Proof.Local.RecoveredSignedKernel.AllocationSum

/-! Genuine source-pattern covariance of the SAME actual cut kernel.
All physical lengths, original cusp labels and loop halfsides are retained. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w z
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups Classical ENNReal BigOperators
namespace WP.V5.RecoveredSigned
open WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.V5.Local.BorderedWP WP.V5.Local.BorderedSource WP.V5.Local.TupleIntegral
open WP.V5.RawFibre WP.V5.SourceSlotRealization WP.V5.Local.CutSlot
open WP.V5.Stage1.CutBoundary WP.V5.BoundaryRelabelProposal.Actual WP.Critical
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

open WP.V5.Stage1.RootedClasses WP.V5.Stage1.RootedGenus
variable {n k:ℕ}(p:SlotPattern k)
  (gen:Fin (Fintype.card (Vertex p))→ℕ)
  (cusps:Fin n→Fin (Fintype.card (Vertex p)))
local notation "D0"=>CutSkeleton.cutData (skeleton p) gen cusps

include hF in
/-- The SAME nominal root WP integral is the original source I_f at its
cusp-first vector x_p(y), independently of the exterior genus/cusp choices.
The two finite equalities here are genuine root genus/cusp identifications;
there is no assumed fibre, measure, or integral identity. -/
theorem nominal_root_integral_eq_source
    (st:∀v,WP.Stable ((D0).genus v) ((D0).boundaryCount v))
    (h0 a:ℕ)(hg:gen (root p)=h0)(ha:cutCuspHistogram cusps (root p)=a)
    (st0:WP.Stable h0 (a+k))(x:Fin (Fintype.card p.Edge)→ℝ)(hx:∀e,0<x e)
    (R:ℝ)(hR:0≤R)(j:ℕ)(hj:0<j)(f:BorelWindowTest R j) :
    (∫Y,F ((D0).genus (root p)) ((D0).boundaryCount (root p)) (st (root p))
      ((D0).boundaryLengths x (root p))
      (actual_boundary_lengths_nonneg (D0) (root p) x (fun e=>(hx e).le)) R hR j hj f Y
        ∂G.wpMeasure ((D0).genus (root p)) ((D0).boundaryCount (root p))
          ((D0).boundaryLengths x (root p)))=
      sourceWPIntegral F h0 a k st0 (p.slotLengths (fun e=>x (edgeLab p e)))
        (fun i=>by rw [source_slot_length p gen cusps];exact hx _) R hR j hj f := by
  have hc:cuspCount (D0) (root p)=a:=by
    calc
      _=Fintype.card {i:Fin n //cusps i=root p}:=cuspCount_eq (D0) (root p)
      _=cutCuspHistogram cusps (root p):=(cutCuspHistogram_eq_card cusps (root p)).symm
      _=a:=ha
  have hs:WP.Stable ((D0).genus (root p)) (cuspCount (D0) (root p)+k):=by
    change WP.Stable (gen (root p)) (cuspCount (D0) (root p)+k)
    rw [hg,hc]
    exact st0
  have hi:=actual_component_WP_integral_eq_source W0 S F hF (D0) (root p)
    (labData p gen cusps) (st (root p)) hs x hx R hR j hj f
  have hga:(⟨(((D0).genus (root p)),cuspCount (D0) (root p)),hs⟩:
      {ga:ℕ×ℕ //WP.Stable ga.1 (ga.2+k)})=⟨(h0,a),st0⟩:=
    Subtype.ext (Prod.ext hg hc)
  have hv:(⟨(fun i=>x (edgeOf (D0) (root p) (labData p gen cusps) i)),
      (fun i=>hx (edgeOf (D0) (root p) (labData p gen cusps) i))⟩:
        {L:Fin k→ℝ //∀i,0<L i})=
      ⟨p.slotLengths (fun e=>x (edgeLab p e)),
        (fun i=>by rw [source_slot_length p gen cusps];exact hx _)⟩:=by
    apply Subtype.ext
    funext i
    exact (source_slot_length p gen cusps x i).symm
  have hz:((⟨(((D0).genus (root p)),cuspCount (D0) (root p)),hs⟩:
      {ga:ℕ×ℕ //WP.Stable ga.1 (ga.2+k)}),
      (⟨(fun i=>x (edgeOf (D0) (root p) (labData p gen cusps) i)),
        (fun i=>hx (edgeOf (D0) (root p) (labData p gen cusps) i))⟩:
        {L:Fin k→ℝ //∀i,0<L i}))=
      ((⟨(h0,a),st0⟩:{ga:ℕ×ℕ //WP.Stable ga.1 (ga.2+k)}),
        (⟨p.slotLengths (fun e=>x (edgeLab p e)),
          (fun i=>by rw [source_slot_length p gen cusps];exact hx _)⟩:
          {L:Fin k→ℝ //∀i,0<L i})):=Prod.ext hga hv
  have he:=congrArg (fun z:({ga:ℕ×ℕ //WP.Stable ga.1 (ga.2+k)})×
      {L:Fin k→ℝ //∀i,0<L i}=>
    sourceWPIntegral F z.1.val.1 z.1.val.2 k z.1.property z.2.val z.2.property R hR j hj f) hz
  exact hi.trans he

include hF in
/-- The root I_f factors out of the literal full child-volume kernel for
any exterior allocation with the SAME prescribed root genus and cusp count. -/
theorem nominal_actual_factor_eq_source
    (st:∀v,WP.Stable ((D0).genus v) ((D0).boundaryCount v))
    (h0 a:ℕ)(hg:gen (root p)=h0)(ha:cutCuspHistogram cusps (root p)=a)
    (st0:WP.Stable h0 (a+k))(x:Fin (Fintype.card p.Edge)→ℝ)(hx:∀e,0<x e)
    (R:ℝ)(hR:0≤R)(j:ℕ)(hj:0<j)(f:BorelWindowTest R j) :
    actualChildSignedFactor F (D0) st (root p) x (fun e=>(hx e).le) R hR j hj f=
      sourceWPIntegral F h0 a k st0 (p.slotLengths (fun e=>x (edgeLab p e)))
        (fun i=>by rw [source_slot_length p gen cusps];exact hx _) R hR j hj f*
      ∏v∈Finset.univ.erase (root p),wpVolume G ((D0).genus v) ((D0).boundaryCount v)
        ((D0).boundaryLengths x v) := by
  unfold actualChildSignedFactor
  exact congrArg (fun z:ℝ=>z*∏v∈Finset.univ.erase (root p),
    wpVolume G ((D0).genus v) ((D0).boundaryCount v) ((D0).boundaryLengths x v))
    (nominal_root_integral_eq_source W0 S F hF p gen cusps st h0 a hg ha st0 x hx R hR j hj f)

/-- The exact integer P power is restored from the original normalized
planar I_f. No positivity or nonzero assertion about I_f itself is used. -/
theorem sourceWPIntegral_planar_normalization (a k:ℕ)(st:WP.Stable 0 (a+k))
    (x:Fin k→ℝ)(hx:∀i,0<x i)(R:ℝ)(hR:0≤R)(j:ℕ)(hj:0<j)(f:BorelWindowTest R j) :
    (2*Real.pi^2)^((a:ℤ)+(k:ℤ)-3)*
      sourceNormalizedPlanarIntegral F a k st x hx R hR j hj f=
      sourceWPIntegral F 0 a k st x hx R hR j hj f := by
  have hP:(2*Real.pi^2)≠0:=by positivity
  unfold sourceNormalizedPlanarIntegral
  rw [←mul_assoc,←zpow_add₀ hP,add_neg_cancel,zpow_zero,one_mul]

end WP.V5.RecoveredSigned
