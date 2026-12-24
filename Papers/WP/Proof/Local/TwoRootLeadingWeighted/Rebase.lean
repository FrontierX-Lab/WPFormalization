import Papers.WP.Proof.Local.TwoRootLeadingWeighted.Density

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v
open scoped Classical BigOperators ENNReal
namespace WP.V5.Stage1.TwoRootWeighted
open Set MeasureTheory WP.External WP.Critical WP.V5.Local WP.V5.Local.CutSlot
open WP.V5.SourceSlotRealization WP.V5.Stage1.TwoRootSkeleton WP.V5.Stage1.PairSourceWeight
open WP.V5.GenuineChildCut WP.V5.RootRegularity WP.V5.CutEdgeReindex
open WP.V5.Stage1.SkeletonSeries WP.V5.Stage1.TwoRootLeading WP.V5.Stage1.LeadingCompact
open WP.V5.Stage1.RootedGenus WP.V5.Stage1.LeadingLimit WP.V5.Spectral
open WP.V5.Stage1.LeadingCandidates WP.V5.Stage1.ActualBoundaryGraph
open WP.Task2.CoefficientsWindows
variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
variable {k1 k2 : ℕ}

/-- The literal original candidate amplitude and its actual cap product. -/
def candidateGeometry (P : WP.PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    (x : LeadingIndex k1 k2) (d : Fin (Fintype.card (Vertex x.1.val)+1)→ℕ)
    (lam : ℝ) (y : PositiveLengths (Fintype.card x.1.val.Edge)) : ℝ :=
  fixedAmplitude P G (twoRootSkeleton x.1.val (Equiv.refl _)) (roots x.1.val)
    (fun _=>0) d x.2.val lam y.val *
    capProductValue P G (capVertices (roots x.1.val) x.2.val).card
      (capDegrees (twoRootSkeleton x.1.val (Equiv.refl _)) (roots x.1.val) x.2.val)
      (capLengths (twoRootSkeleton x.1.val (Equiv.refl _)) (roots x.1.val) x.2.val y.val)
      (WP.XR (WP.densityY lam))

/-- Exact n-scale rebase, BEFORE inserting either scalar root observable.
Both k! factors remain explicit and no lambda/area prefactor is introduced. -/
theorem actual_candidate_geometric_rebase (x : LeadingIndex k1 k2)
    (d : Fin (Fintype.card (Vertex x.1.val)+1)→ℕ) (a0 a1 : ℕ)
    (hd0 : d (selectedRoots x.1.val 0)=a0) (hd1 : d (selectedRoots x.1.val 1)=a1)
    (st0 : WP.Stable 0 (a0+k1)) (st1 : WP.Stable 0 (a1+k2))
    (lam : ℝ) (hlam : 0<lam) (y : PositiveLengths (Fintype.card x.1.val.Edge)) :
    (((k1.factorial:ℝ)*(k2.factorial:ℝ))⁻¹)*candidateGeometry P G x d lam y =
    (wpVolume G 0 (a0+k1) (carrierBoundaryLengths a0 (firstSourceLengths x.1.val y).val)/
      (2*Real.pi^2)^WP.dimension 0 (a0+k1))*
    (wpVolume G 0 (a1+k2) (carrierBoundaryLengths a1 (secondSourceLengths x.1.val y).val)/
      (2*Real.pi^2)^WP.dimension 0 (a1+k2))*
    attachmentCoefficient P G lam a0 (firstSourceLengths x.1.val y) (encode x).1 *
    attachmentCoefficient P G lam a1 (secondSourceLengths x.1.val y) (encode x).2 := by
  let p := x.1.val
  let T := twoRootSkeleton p (Equiv.refl (Fin (Fintype.card p.Edge)))
  obtain ⟨hb,hp,hOther,hvB⟩ := encode_spec x
  let B : Block p := ⟨{Fin.castAdd k2 (encode x).1,Fin.natAdd k1 (encode x).2},hb⟩
  have hv' : Fin.castSucc (outer p B)∈leadingCandidates T (roots p) (fun _=>0) := by
    rw [←hvB]
    exact x.2.property
  have hc : ∀c : Block p,c≠B→c.val.card=1 := by
    intro c hn
    exact hOther c.val c.property (fun he=>hn (Subtype.ext he))
  have hprofile : (∏i,WP.boundaryFactor (WP.densityY lam) (physicalLengths T y.val x.2.val i)) =
      WP.boundaryFactor (WP.densityY lam) ((firstSourceLengths p y).val (encode x).1)*
      WP.boundaryFactor (WP.densityY lam) ((secondSourceLengths p y).val (encode x).2) := by
    rw [hvB,outside_physical_product p B y]
    change (∏s∈{Fin.castAdd k2 (encode x).1,Fin.natAdd k1 (encode x).2},
      WP.boundaryFactor (WP.densityY lam) ((sourceRootLengths p y).val s)) = _
    rw [Finset.prod_pair (distinct_root_slots (encode x).1 (encode x).2)]
    rfl
  have hcaps : capProductValue P G (capVertices (roots p) x.2.val).card
      (capDegrees T (roots p) x.2.val) (capLengths T (roots p) x.2.val y.val)
      (WP.XR (WP.densityY lam)) =
      (∏s∈Finset.univ.erase (encode x).1,
        (planarCapSeries P G ((firstSourceLengths p y).val s) (WP.XR (WP.densityY lam))).re)*
      (∏s∈Finset.univ.erase (encode x).2,
        (planarCapSeries P G ((secondSourceLengths p y).val s) (WP.XR (WP.densityY lam))).re) := by
    rw [hvB,candidate_cap_slots p B hc hp x.1.property hv' y lam hlam]
    exact nonparent_product_split (encode x).1 (encode x).2 _
  have h01 : selectedRoots p 0≠selectedRoots p 1 := by
    intro h
    exact (by decide : (0 : Fin 2)≠1) ((selectedRoots_injective p) h)
  have hd0' : d (selectedRoots p 0)=a0 := hd0
  have hd1' : d (selectedRoots p 1)=a1 := hd1
  have hsum : (∑i∈roots p,(d i:ℤ))=(a0:ℤ)+a1 := by
    rw [roots,Finset.sum_pair h01,hd0',hd1']
  have hfact : (∏i∈roots p,((d i).factorial:ℝ))=(a0.factorial:ℝ)*(a1.factorial:ℝ) := by
    rw [roots,Finset.prod_pair h01,hd0',hd1']
  have hdeg : T.degree x.2.val=2 :=
    (candidate_root_degree T x.1.property (roots p) (roots_nonempty p) (fun _=>0)
      (edge_cover p) x.2.val x.2.property).trans (roots_card p)
  have he := candidate_edge_count p x.2.val x.2.property
  have hx : 0<WP.XR (WP.densityY lam) := by
    have h := (WP.Analysis.physicalDensitySaddle_spec (lam/2) (by positivity)).1
    rw [show 2*(lam/2)=lam by ring] at h
    exact h.1
  have hxp : (WP.XR (WP.densityY lam))^(((∑i∈roots p,d i):ℤ)-(T.degree x.2.val:ℤ)) =
      (WP.XR (WP.densityY lam))^((a0:ℤ)-1)*
      (WP.XR (WP.densityY lam))^((a1:ℤ)-1) := by
    rw [hsum,hdeg,←zpow_add₀ hx.ne']
    congr 1
    push_cast
    ring
  have hpp : (2*Real.pi^2)^(-(Fintype.card p.Edge:ℤ)) =
      (2*Real.pi^2)^(-(k1:ℤ))*(2*Real.pi^2)^(-(k2:ℤ)) := by
    rw [he,←zpow_add₀ (show (2*Real.pi^2:ℝ)≠0 by positivity)]
    congr 1
    push_cast
    ring
  unfold candidateGeometry fixedAmplitude
  change (((k1.factorial:ℝ)*(k2.factorial:ℝ))⁻¹)*
    (((WP.XR (WP.densityY lam))^(((∑i∈roots p,d i):ℤ)-(T.degree x.2.val:ℤ))*
      (2*Real.pi^2)^(-(Fintype.card p.Edge:ℤ))/(∏i∈roots p,((d i).factorial:ℝ)))*
      rootVolumeProduct P G T (roots p) (fun _=>0) d y.val*
      (∏i,WP.boundaryFactor (WP.densityY lam) (physicalLengths T y.val x.2.val i)) *
      capProductValue P G (capVertices (roots p) x.2.val).card
        (capDegrees T (roots p) x.2.val) (capLengths T (roots p) x.2.val y.val)
        (WP.XR (WP.densityY lam))) = _
  rw [hxp,hpp,hfact,actual_two_root_volume_product p d a0 a1 hd0 hd1 st0 st1 y,
    hprofile,hcaps]
  unfold attachmentCoefficient
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

private theorem nn_ratio_cancellation (I V Q : ℝ) (hV : 0≤V) (hQ : 0≤Q)
    (hzero : V=0→I=0) :
    ENNReal.ofReal (I/V)*ENNReal.ofReal (V/Q)=ENNReal.ofReal (I/Q) := by
  rw [←ENNReal.ofReal_mul' (div_nonneg hV hQ)]
  congr 1
  by_cases hv : V=0
  · simp [hv,hzero hv]
  calc
    _ = ((I/V)*V)/Q := by ring
    _ = _ := by rw [div_mul_cancel₀ I hv]

/-- The actual two root ratios are clipped SEPARATELY. Arbitrary signs of
I0/I1 are allowed, including double negatives; zero-volume compatibility is explicit. -/
theorem actual_candidate_nn_rebase (x : LeadingIndex k1 k2)
    (d : Fin (Fintype.card (Vertex x.1.val)+1)→ℕ) (a0 a1 : ℕ)
    (hd0 : d (selectedRoots x.1.val 0)=a0) (hd1 : d (selectedRoots x.1.val 1)=a1)
    (st0 : WP.Stable 0 (a0+k1)) (st1 : WP.Stable 0 (a1+k2))
    (lam : ℝ) (hlam : 0<lam) (y : PositiveLengths (Fintype.card x.1.val.Edge))
    (I0 I1 : ℝ)
    (hz0 : wpVolume G 0 (a0+k1) (carrierBoundaryLengths a0 (firstSourceLengths x.1.val y).val)=0→I0=0)
    (hz1 : wpVolume G 0 (a1+k2) (carrierBoundaryLengths a1 (secondSourceLengths x.1.val y).val)=0→I1=0) :
    ENNReal.ofReal (((k1.factorial:ℝ)*(k2.factorial:ℝ))⁻¹)*
      ENNReal.ofReal (I0/wpVolume G 0 (a0+k1)
        (carrierBoundaryLengths a0 (firstSourceLengths x.1.val y).val))*
      ENNReal.ofReal (I1/wpVolume G 0 (a1+k2)
        (carrierBoundaryLengths a1 (secondSourceLengths x.1.val y).val))*
      ENNReal.ofReal (candidateGeometry P G x d lam y) =
    ENNReal.ofReal (attachmentDensity P G lam a0 (firstSourceLengths x.1.val y) (encode x).1 I0)*
      ENNReal.ofReal (attachmentDensity P G lam a1 (secondSourceLengths x.1.val y) (encode x).2 I1) := by
  let V0 := wpVolume G 0 (a0+k1) (carrierBoundaryLengths a0 (firstSourceLengths x.1.val y).val)
  let V1 := wpVolume G 0 (a1+k2) (carrierBoundaryLengths a1 (secondSourceLengths x.1.val y).val)
  let Q0 := (2*Real.pi^2)^WP.dimension 0 (a0+k1)
  let Q1 := (2*Real.pi^2)^WP.dimension 0 (a1+k2)
  let C0 := attachmentCoefficient P G lam a0 (firstSourceLengths x.1.val y) (encode x).1
  let C1 := attachmentCoefficient P G lam a1 (secondSourceLengths x.1.val y) (encode x).2
  let fact := (((k1.factorial:ℝ)*(k2.factorial:ℝ))⁻¹)
  have hV0 : 0≤V0 := ENNReal.toReal_nonneg
  have hV1 : 0≤V1 := ENNReal.toReal_nonneg
  have hQ0 : 0≤Q0 := by dsimp [Q0];positivity
  have hQ1 : 0≤Q1 := by dsimp [Q1];positivity
  have hC0 : 0≤C0 := attachmentCoefficient_nonneg lam hlam _ _ _
  have hC1 : 0≤C1 := attachmentCoefficient_nonneg lam hlam _ _ _
  have hfact : 0≤fact := by dsimp [fact];positivity
  have hg := actual_candidate_geometric_rebase x d a0 a1 hd0 hd1 st0 st1 lam hlam y (P:=P) (G:=G)
  change fact*candidateGeometry P G x d lam y=(V0/Q0)*(V1/Q1)*C0*C1 at hg
  have hn : ENNReal.ofReal fact*ENNReal.ofReal (candidateGeometry P G x d lam y) =
      ENNReal.ofReal (V0/Q0)*ENNReal.ofReal (V1/Q1)*ENNReal.ofReal C0*ENNReal.ofReal C1 := by
    rw [←ENNReal.ofReal_mul hfact,hg,ENNReal.ofReal_mul' hC1,
      ENNReal.ofReal_mul' hC0,ENNReal.ofReal_mul' (div_nonneg hV1 hQ1)]
  change ENNReal.ofReal fact*ENNReal.ofReal (I0/V0)*ENNReal.ofReal (I1/V1)*
    ENNReal.ofReal (candidateGeometry P G x d lam y) =
    ENNReal.ofReal ((I0/Q0)*C0)*ENNReal.ofReal ((I1/Q1)*C1)
  calc
    _ = ENNReal.ofReal (I0/V0)*ENNReal.ofReal (I1/V1)*
      (ENNReal.ofReal fact*ENNReal.ofReal (candidateGeometry P G x d lam y)) := by ac_rfl
    _ = (ENNReal.ofReal (I0/V0)*ENNReal.ofReal (V0/Q0))*
      (ENNReal.ofReal (I1/V1)*ENNReal.ofReal (V1/Q1))*ENNReal.ofReal C0*ENNReal.ofReal C1 := by
        rw [hn]
        ac_rfl
    _ = ENNReal.ofReal (I0/Q0)*ENNReal.ofReal (I1/Q1)*ENNReal.ofReal C0*ENNReal.ofReal C1 := by
      rw [nn_ratio_cancellation I0 V0 Q0 hV0 hQ0 hz0,
        nn_ratio_cancellation I1 V1 Q1 hV1 hQ1 hz1]
    _ = _ := by
      rw [ENNReal.ofReal_mul' hC0,ENNReal.ofReal_mul' hC1]
      ac_rfl

end WP.V5.Stage1.TwoRootWeighted
